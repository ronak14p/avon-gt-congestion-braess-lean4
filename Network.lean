import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Braess
open Finset

section General
variable {I E A : Type} [Fintype I] [DecidableEq I] [Fintype E]
variable (uses : I → A → E → Bool) (cost : E → ℕ → ℚ)

def load (s : I → A) (e : E) := ∑ i, (uses i (s i) e).toNat

def bill (s : I → A) (i : I) := ∑ e,
  if uses i (s i) e then cost e (load uses s e) else 0

def primitive (c : ℕ → ℚ) (k : ℕ) := ∑ j ∈ range k, c (j+1)

def potential (s : I → A) := ∑ e, primitive (cost e) (load uses s e)

def Exact (P : (I → A) → ℚ) := ∀ s i a,
  P (Function.update s i a) - P s =
    bill uses cost (Function.update s i a) i - bill uses cost s i

def Nash (s : I → A) := ∀ i a, bill uses cost s i ≤ bill uses cost (Function.update s i a) i

theorem rosenthal : Exact uses cost (potential uses cost) := by
  intro s i a
  unfold potential bill
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  let k := ∑ j ∈ univ.erase i, (uses j (s j) e).toNat
  have old : load uses s e = (uses i (s i) e).toNat + k :=
    (add_sum_erase univ (fun j => (uses j (s j) e).toNat) (mem_univ i)).symm
  have new : load uses (Function.update s i a) e = (uses i a e).toNat + k := by
    unfold load
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [new, old, Function.update_self]
  cases h : uses i a e <;> cases h' : uses i (s i) e <;>
    simp [Bool.toNat, primitive, Nat.add_comm 1, sum_range_succ]

theorem nash_iff (s : I → A) :
    Nash uses cost s ↔ ∀ i a, potential uses cost s ≤ potential uses cost (Function.update s i a) := by
  unfold Nash
  apply forall_congr'
  intro i
  apply forall_congr'
  intro a
  constructor <;> intro h <;> linarith [rosenthal uses cost s i a]

theorem exists_nash [Fintype A] [Nonempty A] : ∃ s, Nash uses cost s := by
  obtain ⟨s, _, h⟩ := exists_min_image univ (potential uses cost) univ_nonempty
  exact ⟨s, (nash_iff uses cost s).mpr fun i a => h _ (mem_univ _)⟩

theorem exact_iff (P : (I → A) → ℚ) :
    Exact uses cost P ↔ ∀ s t, P s - potential uses cost s = P t - potential uses cost t := by
  constructor
  · intro h s t
    suffices aux : ∀ (F : Finset I) (u : I → A), (∀ i ∉ F, u i = t i) →
        P u - potential uses cost u = P t - potential uses cost t from
      aux univ s (by simp)
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro u hu
      rw [show u = t from funext (fun i => hu i (by simp))]
    | @insert i F _ ih =>
      intro u hu
      have hh := ih (Function.update u i (t i)) (by
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · rw [Function.update_of_ne hji, hu j (by simp [hji,hj])])
      linarith [h u i (t i), rosenthal uses cost u i (t i)]
  · intro h s i a
    linarith [h s (Function.update s i a), rosenthal uses cost s i a]

def marginal (c : ℕ → ℚ) (k : ℕ) : ℚ := k * c k - (↑(k-1) : ℚ) * c (k-1)

theorem marginal_unique (c p : ℕ → ℚ) :
    (∀ k, primitive p k = k * c k) ↔ ∀ k, p (k+1) = marginal c (k+1) := by
  unfold primitive marginal
  simp only [Nat.add_sub_cancel]
  constructor
  · intro h k
    have hh := h (k+1)
    rw [sum_range_succ] at hh
    linarith [h k]
  · intro h k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, h]; ring

theorem pigou_exact :
    Exact uses (fun e => marginal (cost e)) (fun s => ∑ e, (load uses s e : ℚ) * cost e (load uses s e)) := by
  have h : potential uses (fun e => marginal (cost e)) =
      (fun s => ∑ e, (load uses s e : ℚ) * cost e (load uses s e)) := by
    funext s
    apply sum_congr rfl
    intro e _
    exact (marginal_unique (cost e) _).mpr (fun k => rfl) _
  rw [← h]
  exact rosenthal _ _
end General

def Band (n z : ℕ) (f : ℕ → ℚ) (d : ℚ) :=
  (0 < z → f z ≤ d) ∧ (z < n → d ≤ f (z+1))

def Best (n z : ℕ) (C : ℕ → ℚ) := ∀ y ≤ n, C z ≤ C y

theorem band_best {n z : ℕ} (hz : z ≤ n) (f C : ℕ → ℚ) (d : ℚ)
    (hf : Monotone f) (step : ∀ i, C (i+1) - C i = f (i+1) - d) :
    Band n z f d ↔ Best n z C := by
  constructor
  · rintro ⟨hl,hr⟩ y _
    rcases le_total z y with h | h
    · by_cases e : z = n
      · have : z = y := by omega
        exact this ▸ le_rfl
      have hh := hr (by omega)
      induction y, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        have hm := hf (show z+1 ≤ i+1 by omega)
        exact le_trans (ih (by omega)) (by linarith [step i])
    · induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih =>
        have hm := hf (show i+1 ≤ z by omega)
        exact le_trans (ih (by omega)) (by linarith [hl (by omega), step i])
  · intro h
    constructor
    · intro hpos
      have hs := step (z-1)
      rw [Nat.sub_add_cancel hpos] at hs
      linarith [h (z-1) (by omega)]
    · intro hlt
      linarith [h (z+1) hlt, step z]

def low (n z : ℕ) := (n+z)/2
def high (n z : ℕ) := (n+z+1)/2

def price (t : ℚ) (k : ℕ) : ℚ := (1+t)*k-t
def tollStep (n : ℕ) (g t : ℚ) (z : ℕ) := price t (high n z) + g * price t z

def Six (n z u v : ℕ) (g t d : ℚ) :=
  (u < n → price t v ≤ price t (u+1)) ∧
  (v < n → price t u ≤ price t (v+1)) ∧
  (u < n → d ≤ price t (u+1) + g * price t (z+1)) ∧
  (v < n → d ≤ price t (v+1) + g * price t (z+1)) ∧
  (0 < z → price t v + g * price t z ≤ d) ∧
  (0 < z → price t u + g * price t z ≤ d)

theorem price_le {t : ℚ} (ht : 0 ≤ t) (x y : ℕ) : price t x ≤ price t y ↔ x ≤ y := by
  unfold price
  rw [sub_le_sub_iff_right, mul_le_mul_iff_right₀ (by linarith : 0 < 1+t), Nat.cast_le]

theorem six_iff {n z u v : ℕ} {g t d : ℚ} (ht : 0 ≤ t)
    (hu : u ≤ v) (hv : v ≤ n) (hs : u+v = n+z) :
    Six n z u v g t d ↔ u = low n z ∧ v = high n z ∧ Band n z (tollStep n g t) d := by
  have next : high n (z+1) = low n z + 1 := by unfold high low; omega
  constructor
  · rintro ⟨h,_,a,_,b,_⟩
    have hbal : v ≤ u+1 := by
      by_cases e : u < n
      · exact (price_le ht _ _).mp (h e)
      · omega
    have l : u = low n z := by unfold low; omega
    have r : v = high n z := by unfold high; omega
    refine ⟨l,r,?_,?_⟩
    · unfold tollStep
      rw [← r]
      exact b
    · intro hz
      unfold tollStep
      rw [next, ← l]
      exact a (by omega)
  · rintro ⟨l,r,b,a⟩
    have hbal : v ≤ u+1 := by unfold high low at *; omega
    have ab : u < n → d ≤ price t (u+1) + g * price t (z+1) := by
      intro h
      rw [l, ← next]
      exact a (by omega)
    have bb : 0 < z → price t v + g * price t z ≤ d := by rw [r]; exact b
    exact ⟨fun _ => (price_le ht _ _).mpr hbal, fun _ => (price_le ht _ _).mpr (by omega),
      ab, fun h => le_trans (ab (by omega))
        (add_le_add_left ((price_le ht (u+1) (v+1)).mpr (by omega)) _),
      bb, fun h => le_trans (add_le_add_left ((price_le ht u v).mpr hu) _) (bb h)⟩

def Q (n z : ℕ) : ℚ := (low n z : ℚ)^2 + (high n z : ℚ)^2
def W (n : ℕ) (g d : ℚ) (z : ℕ) : ℚ := Q n z + g*z^2 + d*((n : ℚ)-z)

theorem Q_step (n z : ℕ) : Q n (z+1) - Q n z = 2*(high n (z+1) : ℚ)-1 := by
  have a : low n (z+1) = high n z := by unfold low high; omega
  have b : high n (z+1) = low n z + 1 := by unfold low high; omega
  unfold Q
  rw [a,b]
  push_cast
  ring

theorem toll_mono (n : ℕ) {g t : ℚ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    Monotone (tollStep n g t) := by
  intro x y h
  exact add_le_add ((price_le ht _ _).mpr (by unfold high; omega))
    (mul_le_mul_of_nonneg_left ((price_le ht _ _).mpr h) hg)

theorem pigou_band {n z : ℕ} (hz : z ≤ n) {g : ℚ} (hg : 0 ≤ g) (d : ℚ) :
    Band n z (tollStep n g 1) d ↔ Best n z (W n g d) := by
  apply band_best hz _ _ _ (toll_mono n hg (by norm_num))
  intro i
  unfold W tollStep price
  have h := Q_step n i
  push_cast
  linarith


def raw (n : ℕ) (g d : ℚ) (z u v : ℕ) := (u : ℚ)^2 + (v : ℚ)^2 + g*z^2 + d*((n : ℚ)-z)

theorem balance {n z u v : ℕ} (hu : u ≤ v) (hs : u+v = n+z) (g d : ℚ) :
    W n g d z ≤ raw n g d z u v ∧
    (raw n g d z u v ≤ W n g d z ↔ u = low n z ∧ v = high n z) := by
  have ha : (u : ℚ)+v = low n z + (high n z : ℚ) := by
    exact_mod_cast (show u+v = low n z + high n z by unfold low high; omega)
  unfold W Q raw
  by_cases h : u = low n z
  · have h' : v = high n z := by unfold low high at *; omega
    simp [h,h']
  have hx : (u : ℚ) < low n z := by
    exact_mod_cast (show u < low n z by unfold low at *; omega)
  have hy : (u : ℚ) < high n z := by
    exact_mod_cast (show u < high n z by unfold low high at *; omega)
  have hv : (v : ℚ) = low n z + (high n z : ℚ) - u := by linarith
  rw [hv]
  simp only [h, false_and, iff_false, not_le]
  constructor <;> nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

def Optimal (n z u v : ℕ) (g d : ℚ) := ∀ y a b : ℕ, a ≤ b → b ≤ n → a+b = n+y →
  raw n g d z u v ≤ raw n g d y a b

theorem pigou_optimal {n z u v : ℕ} {g : ℚ} (hg : 0 ≤ g) (d : ℚ)
    (hu : u ≤ v) (hv : v ≤ n) (hs : u+v = n+z) :
    Six n z u v g 1 d ↔ Optimal n z u v g d := by
  rw [six_iff (by norm_num) hu hv hs, pigou_band (by omega) hg]
  constructor
  · rintro ⟨rfl,rfl,h⟩ y a b hab hbn he
    exact le_trans (h y (by omega)) (balance hab he g d).1
  · intro h
    have hb : Best n z (W n g d) := by
      intro y hy
      apply le_trans (balance hu hs g d).1
      exact h y (low n y) (high n y) (by unfold low high; omega)
        (by unfold high; omega) (by unfold low high; omega)
    have eq := (balance hu hs g d).2.mp (h z (low n z) (high n z)
      (by unfold low high; omega) (by unfold high; omega) (by unfold low high; omega))
    exact ⟨eq.1,eq.2,hb⟩

def hazard (n : ℕ) (g : ℚ) (z : ℕ) := (Q n z - Q n 0) / z + g*z

theorem harm_iff {n z : ℕ} (hz : 0 < z) (g d : ℚ) :
    W n g d 0 < W n g d z ↔ d < hazard n g z := by
  unfold W hazard
  rw [← sub_lt_iff_lt_add (a := d), lt_div_iff₀ (by positivity : (0:ℚ) < z)]
  push_cast
  constructor <;> intro h <;> linarith

theorem braess_threshold {n z u v : ℕ} (g d : ℚ)
    (hu : u ≤ v) (hv : v ≤ n) (hs : u+v = n+z) :
    Six n z u v g 0 d ∧ W n g d 0 < raw n g d z u v ↔
    u = low n z ∧ v = high n z ∧ 0 < z ∧
    tollStep n g 0 z ≤ d ∧ (z < n → d ≤ tollStep n g 0 (z+1)) ∧ d < hazard n g z := by
  rw [six_iff (by norm_num) hu hv hs]
  constructor
  · rintro ⟨⟨rfl,rfl,l,r⟩,h⟩
    change W n g d 0 < W n g d z at h
    have hp : 0 < z := by
      by_contra! e
      rw [show z = 0 by omega] at h
      exact lt_irrefl _ h
    exact ⟨rfl,rfl,hp,l hp,r,(harm_iff hp g d).mp h⟩
  · rintro ⟨rfl,rfl,hp,l,r,h⟩
    exact ⟨⟨rfl,rfl,fun _ => l,r⟩,(harm_iff hp g d).mpr h⟩

def sp (n : ℕ) (d : ℚ) (z : ℕ) : ℚ := (z : ℚ)^2 + d*((n : ℚ)-z)
theorem sp_pigou {n z : ℕ} (hz : z ≤ n) (d : ℚ) :
    Band n z (price 1) d ↔ Best n z (sp n d) := by
  apply band_best hz
  · exact fun i j hij => (price_le (by norm_num) i j).mpr hij
  · intro i
    unfold sp price
    push_cast
    ring

theorem sp_no_harm {n z : ℕ} {d : ℚ} (h : Band n z (price 0) d) :
    sp n d z ≤ sp n d 0 := by
  rcases z.eq_zero_or_pos with e | e
  · rw [e]
  have l := h.1 e
  simp [price] at l
  unfold sp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg z)]

theorem sharp_toll {n : ℕ} (hn : 2 ≤ n) {g t : ℚ} (hg : 0 ≤ g) :
    (∀ d : ℚ, Band n n (tollStep n g t) d ↔ Best n n (W n g d)) ↔ t = 1 := by
  simp_rw [← pigou_band (le_refl n) hg, Band, show 0 < n by omega, not_lt.mpr (le_refl n)]
  simp only [true_implies, false_implies, and_true]
  constructor
  · intro h
    have he := le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
    unfold tollStep price at he
    rw [show high n n = n by unfold high; omega] at he
    have hh : (t-1)*((1+g)*((n:ℚ)-1)) = 0 := by linarith
    have hn' : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (ne_of_gt (mul_pos (by linarith) (by linarith))))
  · intro he
    simp [he]
end Braess
