import Network
namespace Braess

def par (s : ℕ) : ℚ := ↑(s%2)

theorem Q_formula (n z : ℕ) : 2 * Q n z = ((n:ℚ)+z)^2 + par (n+z) := by
  have h : (high n z : ℚ) = low n z + par (n+z) := by
    unfold par
    exact_mod_cast (show high n z = low n z + (n+z)%2 by unfold low high; omega)
  have hs : (n:ℚ)+z = 2*low n z + par (n+z) := by
    unfold par
    exact_mod_cast (show n+z = 2*low n z + (n+z)%2 by unfold low; omega)
  unfold Q
  rw [h,hs]
  rcases show par (n+z) = 0 ∨ par (n+z) = 1 by unfold par; norm_cast; omega with e|e <;>
    rw [e] <;> ring

def A (n : ℕ) (g : ℚ) := tollStep n g 0

theorem A_formula (n z : ℕ) (g : ℚ) :
    A n g z = ((n:ℚ)+z+par (n+z))/2 + g*z := by
  have h : 2*(high n z:ℚ) = n+(z:ℚ)+par (n+z) := by
    unfold par
    exact_mod_cast (show 2*high n z = n+z+(n+z)%2 by unfold high; omega)
  unfold A tollStep price
  linarith

theorem par_bounds (x : ℕ) : 0 ≤ par x ∧ par x ≤ 1 := by
  unfold par
  exact ⟨by positivity, by exact_mod_cast (show x%2 ≤ 1 by omega)⟩

theorem gap_split {n z : ℕ} (hz : 0 < z) (g : ℚ) :
    hazard n g z < A n g (z+1) ↔
    ((n:ℚ) - 1 - par (n+z+1))/2 + (par (n+z) - par n)/(2*z) < g := by
  unfold hazard
  rw [A_formula, ← Nat.add_assoc, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : (0:ℚ) < z),
    add_comm ((_ - 1 - _) / 2), ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity : (0:ℚ) < 2*z)]
  have h := Q_formula n 0
  simp only [Nat.cast_zero, add_zero] at h
  push_cast
  constructor <;> intro hh <;> linarith [Q_formula n z]

theorem window_nonempty {n z : ℕ} (hn : 4 ≤ n) (hz : 0 < z) (g : ℚ) :
    A n g z < hazard n g z := by
  unfold hazard
  rw [A_formula, add_lt_add_iff_right, lt_div_iff₀ (by positivity : (0:ℚ) < z)]
  have h := Q_formula n 0
  simp only [Nat.cast_zero, add_zero] at h
  have hn' : (4:ℚ) ≤ n := by exact_mod_cast hn
  have hz' : (1:ℚ) ≤ z := by exact_mod_cast hz
  nlinarith [Q_formula n z, (par_bounds n).2, (par_bounds (n+z)).1,
    mul_le_mul_of_nonneg_right (par_bounds (n+z)).2 (Nat.cast_nonneg z)]

def D (n : ℕ) (g : ℚ) (z : ℕ) : ℚ := n+(1+g)*z
def G (n : ℕ) (g : ℚ) (z h : ℕ) :=
  W n g (A n g z) z - W n g (A n g z) (z-h)

theorem onset_cost (n z : ℕ) (g : ℚ) :
    W n g (A n g z) z = n*D n g z + par (n+z)*(n-(z:ℚ)+1)/2 := by
  unfold W D
  rw [A_formula]
  linarith [Q_formula n z]

theorem gain {z h : ℕ} (hh : h ≤ z) (n : ℕ) (g : ℚ) :
    G n g z h = h*((n:ℚ)/2+(1/2+g)*z) - (1/2+g)*(h:ℚ)^2 -
      (((h:ℚ)-1)*par (n+z) + par (n+(z-h)))/2 := by
  unfold G W
  rw [A_formula, Nat.cast_sub hh]
  have hq := Q_formula n (z-h)
  rw [Nat.cast_sub hh] at hq
  linarith [Q_formula n z]

theorem end_gain {n h : ℕ} (hh : h ≤ n) (g : ℚ) :
    G n g n h = h*(1+g)*n - (1/2+g)*(h:ℚ)^2 - par h/2 := by
  rw [gain hh, show par (n+n) = 0 by unfold par; norm_cast; omega,
    show par (n+(n-h)) = par h by unfold par; congr 1; omega]
  ring

theorem compare_gain {n z h : ℕ} {g : ℚ} (hg : 0 ≤ g) (hz : z ≤ n)
    (hh : h ≤ z) (h2 : 2 ≤ h) :
    D n g n * G n g z h ≤ D n g z * G n g n h := by
  have hpar : par h ≤ ((h:ℚ)-1)*par (n+z)+par (n+(z-h)) := by
    by_cases e : (n+z)%2 = 0
    · rw [show par (n+z) = 0 by simp [par,e],
        show par (n+(z-h)) = par h by unfold par; congr 1; omega]
      simp
    · rw [show par (n+z) = 1 by unfold par; norm_cast; omega]
      have ht : (2:ℚ) ≤ h := by exact_mod_cast h2
      linarith [(par_bounds h).2, (par_bounds (n+(z-h))).1]
  have hz' : (0:ℚ) ≤ n-(z:ℚ) := sub_nonneg.mpr (by exact_mod_cast hz)
  have hd : 0 ≤ D n g n := by unfold D; positivity
  have hd' : 0 ≤ D n g n - D n g z := by
    unfold D
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1+g) hz']
  have ht := (par_bounds h).1
  rw [gain hh, end_gain (le_trans hh hz)]
  have h1 := mul_le_mul_of_nonneg_left hpar hd
  have h3 := mul_nonneg hd' (by positivity : 0 ≤ (1/2+g)*(h:ℚ)^2 + par h/2)
  have h4 : 0 ≤ (h:ℚ)*g*n*(n-(z:ℚ)) := by positivity
  unfold D at *
  linarith only [h1,h3,h4]

theorem compare_one {n z : ℕ} {g : ℚ} (hg : 0 ≤ g) (hn : 4 ≤ n)
    (hz : z ≤ n) (h1 : 1 ≤ z) :
    D n g n * G n g z 1 ≤ D n g z * G n g n 2 := by
  have hn' : (4:ℚ) ≤ n := by exact_mod_cast hn
  have hzn : (0:ℚ) ≤ n-(z:ℚ) := sub_nonneg.mpr (by exact_mod_cast hz)
  have hz' : (0:ℚ) ≤ z := by positivity
  have hd : 0 ≤ D n g n := by unfold D; positivity
  have hdz : (n:ℚ) ≤ D n g z := by unfold D; exact le_add_of_nonneg_right (by positivity)
  have hdn : D n g z ≤ D n g n := by
    unfold D
    nlinarith [mul_nonneg hg hzn]
  have aux : D n g n * G n g z 1 ≤ D n g z * G n g n 1 + D n g n/2 := by
    rw [gain h1, end_gain (by omega), show par 1 = 1 by norm_num [par]]
    push_cast
    have h := mul_nonneg hd (par_bounds (n+(z-1))).1
    have k := mul_nonneg (sub_nonneg.mpr hdn) (by linarith : 0 ≤ 1+g)
    have j : 0 ≤ g*n*(n-(z:ℚ)) := by positivity
    unfold D at *
    linarith only [h,k,j]
  apply le_trans aux
  have aux2 : 1+g ≤ G n g n 2 - G n g n 1 := by
    rw [end_gain (by omega), end_gain (by omega)]
    norm_num [par]
    nlinarith
  have aux3 : D n g n/2 ≤ (n:ℚ)*(1+g) := by
    unfold D
    nlinarith
  linarith [mul_le_mul_of_nonneg_left aux2 (le_trans (Nat.cast_nonneg n) hdz),
    mul_le_mul_of_nonneg_right hdz (by linarith : 0 ≤ 1+g)]

theorem cold_bound {n z h : ℕ} {g R : ℚ} (hg : 0 ≤ g) (hn : 4 ≤ n)
    (hz : z ≤ n) (hh : h ≤ z) (hr : 0 ≤ R)
    (cap : ∀ i ≤ n, G n g n i ≤ R*W n g (A n g n) n) :
    G n g z h ≤ R*W n g (A n g z) z := by
  by_cases h0 : h = 0
  · rw [h0, G, Nat.sub_zero, sub_self, onset_cost]
    have k : (z:ℚ) ≤ n := by exact_mod_cast hz
    have hnn := (par_bounds (n+z)).1
    have a : 0 ≤ (n:ℚ)-z+1 := by linarith
    unfold D
    positivity
  obtain ⟨i,hi,cmp⟩ : ∃ i ≤ n, D n g n * G n g z h ≤ D n g z * G n g n i := by
    by_cases e : h = 1
    · subst h
      exact ⟨2,by omega,compare_one hg hn hz hh⟩
    exact ⟨h,by omega,compare_gain hg hz hh (by omega)⟩
  have hcap := cap i hi
  rw [onset_cost, show par (n+n) = 0 by unfold par; norm_cast; omega] at hcap
  have hd : 0 ≤ D n g z := by unfold D; positivity
  have hdn : 0 < D n g n := by
    have : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold D
    positivity
  have a : (z:ℚ) ≤ n := by exact_mod_cast hz
  have b : 0 ≤ (n:ℚ)-z+1 := by linarith
  have p := (par_bounds (n+z)).1
  rw [onset_cost]
  apply (mul_le_mul_iff_right₀ hdn).mp
  linarith only [cmp,mul_le_mul_of_nonneg_left hcap hd,
    show 0 ≤ D n g n * R * par (n+z) * ((n:ℚ)-z+1) by positivity]

theorem upward {n z y : ℕ} {g d : ℚ} (hg : 0 ≤ g)
    (he : Band n z (A n g) d) (hy : z ≤ y) (hyn : y ≤ n) :
    W n g d z ≤ W n g d y := by
  induction y, hy using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans (ih (by omega))
    have h1 := he.2 (by omega)
    have h2 := toll_mono n hg (le_refl 0) (show z+1 ≤ i+1 by omega)
    have h3 : (1:ℚ) ≤ high n (i+1) := by
      exact_mod_cast (show 1 ≤ high n (i+1) by unfold high; omega)
    unfold A tollStep price at h1
    unfold tollStep price at h2
    unfold W
    push_cast at *
    linarith [Q_step n i, mul_nonneg hg (Nat.cast_nonneg (α:=ℚ) i)]

theorem sharp_poa {n z : ℕ} {g d R : ℚ} (hg : 0 ≤ g) (hn : 4 ≤ n)
    (hz : z ≤ n) (he : Band n z (A n g) d) (hr : 0 ≤ R)
    (cap : ∀ i ≤ n, G n g n i ≤ R*W n g (A n g n) n)
    (y : ℕ) (hy : y ≤ n) (hc : 0 ≤ W n g d z) :
    W n g d z - W n g d y ≤ R*W n g d z := by
  rcases le_or_gt z y with h | h
  · exact le_trans (sub_nonpos.mpr (upward hg he h hy)) (mul_nonneg hr hc)
  have h0 := cold_bound hg hn hz (show z-y ≤ z by omega) hr cap
  unfold G at h0
  rw [show z-(z-y) = y by omega] at h0
  have h1 := sub_nonneg.mpr (he.1 (by omega))
  have h2 : 0 ≤ (z:ℚ)-y := sub_nonneg.mpr (by exact_mod_cast h.le)
  have h3 : 0 ≤ (n:ℚ)-z := sub_nonneg.mpr (by exact_mod_cast hz)
  unfold W at *
  linarith only [h0,mul_nonneg h1 h2,mul_nonneg hr (mul_nonneg h1 h3)]

theorem attained (n : ℕ) (g : ℚ) : Band n n (A n g) (A n g n) :=
  ⟨fun _ => le_rfl,fun h => False.elim (lt_irrefl _ h)⟩

theorem sp_bound {n z y : ℕ} {d : ℚ} (hn : 0 < n) (hz : z ≤ n)
    (hy : y ≤ n) (he : Band n z (price 0) d) (hd : 0 ≤ d) :
    (n:ℚ)^2 * (sp n d z - sp n d y) ≤
      (low n 0:ℚ) * high n 0 * sp n d z := by
  have hn' : (0:ℚ) < n := by positivity
  have hnz : 0 ≤ (n:ℚ)-z := sub_nonneg.mpr (by exact_mod_cast hz)
  have hc : 0 ≤ sp n d z := by unfold sp; positivity
  rcases le_or_gt z y with h | h
  · have hs : sp n d z ≤ sp n d y := by
      rcases h.eq_or_lt with e | e
      · rw [e]
      have hr := he.2 (by omega)
      simp [price] at hr
      have ht : (z:ℚ)+1 ≤ y := by exact_mod_cast e
      unfold sp
      nlinarith [mul_nonneg (show 0 ≤ (y:ℚ)-z by linarith)
        (show 0 ≤ (y:ℚ)+z-d by linarith [Nat.cast_nonneg (α:=ℚ) z])]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hs))
      (by positivity)
  have hL : (y:ℚ)*((n:ℚ)-y) ≤ (low n 0:ℚ) * high n 0 := by
    have hsum : (n:ℚ) = (low n 0:ℚ)+high n 0 := by
      exact_mod_cast (show n = low n 0 + high n 0 by unfold low high; omega)
    rw [hsum]
    rcases show y ≤ low n 0 ∨ high n 0 ≤ y by unfold low high; omega with hl|hr
    · have hl' : (y:ℚ) ≤ low n 0 := by exact_mod_cast hl
      have hu' : (y:ℚ) ≤ high n 0 := by
        exact_mod_cast (show y ≤ high n 0 by unfold low high at *; omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu')]
    · have hu' : (high n 0:ℚ) ≤ y := by exact_mod_cast hr
      have hl' : (low n 0:ℚ) ≤ y := by
        exact_mod_cast (show low n 0 ≤ y by unfold low high at *; omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu')]
  have hl := he.1 (by omega)
  simp [price] at hl
  have hzy : 0 ≤ (z:ℚ)-y := sub_nonneg.mpr (by exact_mod_cast h.le)
  have hd' := sub_nonneg.mpr hl
  unfold sp
  linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ (n:ℚ)*z by positivity),
    show 0 ≤ (n:ℚ)*(n-(z:ℚ))*(y:ℚ)^2 by positivity,
    show 0 ≤ (n:ℚ)^2*(d-z)*((z:ℚ)-y) by positivity,
    show 0 ≤ (low n 0:ℚ)*high n 0*(d-z)*((n:ℚ)-z) by positivity]

theorem sp_attained (n : ℕ) :
    Band n n (price 0) n ∧
    (n:ℚ)^2 * (sp n n n - sp n n (low n 0)) = (low n 0:ℚ) * high n 0 * sp n n n := by
  have hsum : (n:ℚ) = (low n 0:ℚ)+high n 0 := by
    exact_mod_cast (show n = low n 0 + high n 0 by unfold low high; omega)
  constructor
  · simp [Band,price]
  · unfold sp
    rw [hsum]
    ring

theorem worst_case {n z y m : ℕ} {g d : ℚ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hn : 4 ≤ n)
    (hz : z ≤ n) (he : Band n z (A n g) d) (hy : y ≤ n) (hm : m ≤ n)
    (opt : Band n m (tollStep n g 1) (A n g n)) :
    W n g d z * W n g (A n g n) m ≤ W n g d y * W n g (A n g n) n := by
  have hb := (pigou_band hm hg _).mp opt
  let N := W n g (A n g n) n
  let M := W n g (A n g n) m
  have hN : 0 < N := by
    unfold N
    rw [onset_cost, show par (n+n) = 0 by unfold par; norm_cast; omega]
    have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    unfold D
    simp only [zero_mul, zero_div, add_zero]
    positivity
  have hr : 0 ≤ (N-M)/N := div_nonneg (sub_nonneg.mpr (hb n le_rfl)) hN.le
  have hc : 0 ≤ W n g d z := by
    have h : 0 ≤ (n:ℚ)-z := sub_nonneg.mpr (by exact_mod_cast hz)
    unfold W Q
    positivity
  have cap : ∀ i ≤ n, G n g n i ≤ (N-M)/N * N := by
    intro i _
    rw [div_mul_cancel₀ _ hN.ne']
    exact sub_le_sub_left (hb (n-i) (by omega)) N
  have h := sharp_poa hg hn hz he hr cap y hy hc
  rw [div_mul_eq_mul_div, le_div_iff₀ hN] at h
  change W n g d z * M ≤ W n g d y * N
  linarith only [h]

theorem uniform_poa {n z : ℕ} {g d : ℚ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hn : 4 ≤ n)
    (hz : z ≤ n) (he : Band n z (A n g) d) (y : ℕ) (hy : y ≤ n) :
    (3*(n:ℚ)^2 + par n)*W n g d z ≤ 4*(n:ℚ)^2*W n g d y := by
  have hn' : (4:ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℚ) < n := by linarith
  have hr : 0 ≤ ((n:ℚ)^2 - par n)/(4*(n:ℚ)^2) :=
    div_nonneg (by nlinarith [(par_bounds n).2]) (by positivity)
  have cap : ∀ i ≤ n, G n g n i ≤ ((n:ℚ)^2 - par n)/(4*(n:ℚ)^2)*W n g (A n g n) n := by
    intro i hi
    have h1 : par n ≤ ((n:ℚ)-i)^2 + par i := by
      rcases hi.eq_or_lt with e | e
      · subst i
        simp
      have h : (i:ℚ)+1 ≤ n := by exact_mod_cast e
      nlinarith [(par_bounds n).2,(par_bounds i).1]
    have h2 : par n ≤ ((n:ℚ)-2*i)^2 := by
      rcases lt_trichotomy n (2*i) with e|e|e
      · have h : (n:ℚ)+1 ≤ 2*i := by exact_mod_cast e
        nlinarith [(par_bounds n).2]
      · rw [show par n = 0 by unfold par; norm_cast; omega]
        exact sq_nonneg _
      · have h : 2*(i:ℚ)+1 ≤ n := by exact_mod_cast e
        nlinarith [(par_bounds n).2]
    rw [end_gain hi, onset_cost, show par (n+n) = 0 by unfold par; norm_cast; omega]
    unfold D
    have heq : ((n:ℚ)^2 - par n)/(4*(n:ℚ)^2) *
        (n*(n+(1+g)*n)+0*((n:ℚ)-n+1)/2) = ((n:ℚ)^2-par n)*(2+g)/4 := by
      field_simp
      ring
    rw [heq]
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hg]
  have hc : 0 ≤ W n g d z := by
    have h : 0 ≤ (n:ℚ)-z := sub_nonneg.mpr (by exact_mod_cast hz)
    unfold W Q
    positivity
  have h := sharp_poa hg hn hz he hr cap y hy hc
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4*(n:ℚ)^2)] at h
  linarith only [h]

theorem uniform_attained (n : ℕ) :
    Band n n (A n 0) n ∧
    (3*(n:ℚ)^2 + par n)*W n 0 n n = 4*(n:ℚ)^2*W n 0 n 0 := by
  have hp : par (n+n) = 0 := by unfold par; norm_cast; omega
  constructor
  · have h := attained n 0
    rwa [show A n 0 n = n by rw [A_formula,hp]; ring] at h
  · have h := Q_formula n n
    have h0 := Q_formula n 0
    rw [hp] at h
    simp only [Nat.cast_zero, add_zero] at h0
    unfold W
    rw [show Q n n = 2*(n:ℚ)^2 by linarith, show Q n 0 = ((n:ℚ)^2+par n)/2 by linarith]
    push_cast
    ring

def gamma (n z : ℕ) : ℚ :=
  ((n:ℚ) - 1 - par (n+z+1))/2 + (par (n+z) - par n)/(2*z)

theorem gamma_range (n z : ℕ) (hz : 0 < z) :
    (↑(n/2):ℚ)-1 ≤ gamma n z ∧ gamma n z ≤ (↑(n/2):ℚ) := by
  have hn : (n:ℚ) = 2*(↑(n/2):ℚ)+par n := by
    unfold par
    exact_mod_cast (show n = 2*(n/2)+n%2 by omega)
  have ht : (1:ℚ) ≤ z := by exact_mod_cast hz
  have hp : par (n+z+1) = 1-par (n+z) := by
    rw [eq_sub_iff_add_eq]
    unfold par
    exact_mod_cast (show (n+z+1)%2+(n+z)%2 = 1 by omega)
  have hlo : -(par n)/2 ≤ (par (n+z)-par n)/(2*z) := by
    rw [le_div_iff₀ (by positivity : (0:ℚ) < 2*z)]
    nlinarith [(par_bounds (n+z)).1, (par_bounds n).1]
  have hhi : (par (n+z)-par n)/(2*z) ≤ (1-par n)/2 := by
    rw [div_le_iff₀ (by positivity : (0:ℚ) < 2*z)]
    nlinarith [(par_bounds (n+z)).2, (par_bounds n).2]
  unfold gamma
  constructor <;> linarith [(par_bounds (n+z)).1,(par_bounds (n+z)).2]

theorem gamma_extrema (n : ℕ) :
    (gamma n 1 = (↑(n/2):ℚ) ∧ gamma n 2 = (↑(n/2):ℚ)-1) ∨
    (gamma n 2 = (↑(n/2):ℚ) ∧ gamma n 1 = (↑(n/2):ℚ)-1) := by
  have hn : (n:ℚ) = 2*(↑(n/2):ℚ)+par n := by
    unfold par
    exact_mod_cast (show n = 2*(n/2)+n%2 by omega)
  have h2 : par (n+2) = par n := by unfold par; congr 1; omega
  have h1 : par (n+1) = 1-par n := by
    rw [eq_sub_iff_add_eq]
    unfold par
    exact_mod_cast (show (n+1)%2+n%2 = 1 by omega)
  have h3 : par (n+2+1) = par (n+1) := by unfold par; congr 1; omega
  unfold gamma
  rw [h3,h1,h2]
  push_cast
  rcases show par n = 0 ∨ par n = 1 by unfold par; norm_cast; omega with e|e
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem all_gaps {n : ℕ} (hn : 4 ≤ n) (g : ℚ) :
    (∀ j, 0 < j → j < n → hazard n g j < A n g (j+1)) ↔ (↑(n/2):ℚ) < g := by
  constructor
  · intro h
    have h1 : gamma n 1 < g := (gap_split (by decide : 0 < 1) g).mp (h 1 (by decide) (by omega))
    have h2 : gamma n 2 < g := (gap_split (by decide : 0 < 2) g).mp (h 2 (by decide) (by omega))
    rcases gamma_extrema n with a|a <;> linarith [a.1]
  · intro h j hj _
    exact (gap_split hj g).mpr (lt_of_le_of_lt (gamma_range n j hj).2 h)
end Braess
