import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Finite-sum insertion bound for a product of overlapping penalties.
   Each penalty has a specified marginal after deleting its neighbours.
   No mutual independence of the remaining indicators is required here. -/

open Finset

namespace Insertion

variable {Ω ι : Type*} [Fintype Ω]

def mass (w : Ω → ℝ) : ℝ := ∑ x, w x
def val (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x
noncomputable def factor (b : ι → Ω → ℝ) (s : Finset ι) (x : Ω) : ℝ :=
  ∏ j ∈ s, (1 - b j x / 3)

omit [Fintype Ω] in
lemma bounds (b : ι → Ω → ℝ) (hb : ∀ j x, b j x ∈ Set.Icc (0:ℝ) 1)
    (x : Ω) (s : Finset ι) :
    (2/3:ℝ)^s.card ≤ factor b s x ∧ factor b s x ≤ 1 ∧
    1 - factor b s x ≤ (∑ j ∈ s, b j x) / 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factor]
  | @insert j s hj ih =>
    have hfac : factor b (insert j s) x = (1-b j x/3)*factor b s x := by
      simp [factor, hj]
    have h₀ := (hb j x).1
    have h₁ := (hb j x).2
    rw [hfac, card_insert_of_notMem hj, pow_succ, sum_insert hj]
    obtain ⟨lo, hi, rem⟩ := ih
    have hp : (0:ℝ) < (2/3:ℝ)^s.card := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm ((2/3:ℝ)^s.card)]
      exact mul_le_mul (by linarith) lo hp.le (by linarith)
    · nlinarith
    · nlinarith

lemma transfer (w F b : Ω → ℝ) (u c : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, 0 ≤ b x)
    (hF : ∀ x, F x ≤ 1) (hc : ∀ x, 1 ≤ c * F x)
    (hu : 0 ≤ u) (he : val w b = u * mass w) :
    val (fun x => w x * F x) b ≤ c * u * mass (fun x => w x * F x) := by
  have h₁ : val (fun x => w x * F x) b ≤ val w b := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw x) (hF x)) (hb x)
  have h₂ : mass w ≤ c * mass (fun x => w x * F x) := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    simpa only [mul_left_comm c (w x), mul_one] using
      mul_le_mul_of_nonneg_left (hc x) (hw x)
  rw [he] at h₁
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ hu).trans_eq (by ring))

/-- Insert one more event A. The neighbours already present have penalties
bounded by C times their original rates, under the outside tilt w. -/
theorem conditional_bound
    (w A : Ω → ℝ) (b : ι → Ω → ℝ) (s : Finset ι)
    (u : ℝ) (C : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw₀ : 0 < mass w)
    (hA : ∀ x, A x ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j x, b j x ∈ Set.Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (hAv : val w A = u * mass w)
    (hB : ∀ j ∈ s, val w (b j) ≤ C j * u * mass w) :
    let W := fun x => w x * factor b s x
    val W A / mass W ≤ u + (3/2:ℝ)^s.card * (∑ j ∈ s, C j) * u^2 / 3 := by
  let W := fun x => w x * factor b s x
  let c : ℝ := (3/2:ℝ)^s.card
  have hc : 0 < c := by unfold c; positivity
  have hp : ∀ x, 1 ≤ c * factor b s x := by
    intro x
    have h := mul_le_mul_of_nonneg_left (bounds b hb x s).1 hc.le
    unfold c at *
    rw [← mul_pow, show (3/2:ℝ)*(2/3) = 1 by norm_num, one_pow] at h
    exact h
  have hwc : mass w ≤ c * mass W := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    change w x ≤ c * (w x * factor b s x)
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (hw x) (hp x)
  have hwW : 0 < mass W := pos_of_mul_pos_right (hw₀.trans_le hwc) hc.le
  have hAw : val W A ≤ u * mass w := by
    rw [← hAv]
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hw x) (bounds b hb x s).2.1) (hA x).1
  have hcost : mass w - mass W ≤ ((∑ j ∈ s, C j) * u * mass w) / 3 := by
    calc
      mass w - mass W = ∑ x, w x * (1-factor b s x) := by
        unfold mass W
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ x, w x * ((∑ j ∈ s, b j x)/3) := by
        exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (bounds b hb x s).2.2 (hw x))
      _ = (∑ j ∈ s, val w (b j))/3 := by
        simp_rw [← mul_div_assoc, Finset.mul_sum]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_comm]
        rfl
      _ ≤ _ := by
        simp_rw [Finset.sum_mul]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum hB) (by norm_num)
  have hU : 0 ≤ (∑ j ∈ s, C j) * u := by
    rw [Finset.sum_mul]
    apply Finset.sum_nonneg
    intro j hj
    apply nonneg_of_mul_nonneg_left _ hw₀
    exact (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hw x) (hb j x).1).trans (hB j hj)
  change val W A / mass W ≤ u + c * (∑ j ∈ s, C j) * u^2 / 3
  apply (div_le_iff₀ hwW).2
  have hs := mul_le_mul_of_nonneg_left hwc hU
  have ht := mul_le_mul_of_nonneg_left hcost hu
  have hz := mul_le_mul_of_nonneg_left hs hu
  linarith only [hAw, ht, hz]

lemma log_bound (u q e : ℝ)
    (hu : u ≤ 1) (hq : q ≤ 1)
    (he : 0 ≤ e) (h : q ≤ u + e) :
    -(u/3 + u^2/6 + e/2) ≤ Real.log (1-q/3) := by
  have hu' : 0 < 1-u/3 := by linarith
  have hq' : 0 < 1-q/3 := by linarith
  have h₁ : (1-u/3)⁻¹ ≤ 1+u/3+u^2/6 := by
    rw [← one_div, div_le_iff₀ hu']
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hu')
  rw [Real.log_inv] at h₂
  have h₃ : (1-u/3)/(1-q/3) ≤ 1 + e/2 := by
    rw [div_le_iff₀ hq']
    nlinarith [mul_le_mul_of_nonneg_right hq he]
  have h₄ := Real.log_le_sub_one_of_pos (div_pos hu' hq')
  rw [Real.log_div hu'.ne' hq'.ne'] at h₄
  linarith only [h₁,h₂,h₃,h₄]


/-- A single insertion in a system of overlapping two-step tests.
The weights w include all previous tests disjoint from the new one. Each
b j has its original rate u after a further specified set t j of tests
is removed. Those mean identities are the only probabilistic hypotheses. -/
theorem log_insertion {κ : Type*} (w A : Ω → ℝ) (s : Finset ι)
    (b : ι → Ω → ℝ) (d : κ → Ω → ℝ) (t : ι → Finset κ)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x, 0 ≤ w x) (hw₀ : 0 < mass w)
    (hA : ∀ x, A x ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j x, b j x ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ j x, d j x ∈ Set.Icc (0:ℝ) 1)
    (hAv : val w A = u * mass w)
    (hremove : ∀ j ∈ s, ∃ v : Ω → ℝ, (∀ x, 0 ≤ v x) ∧
      val v (b j) = u * mass v ∧ w = fun x => v x * factor d (t j) x) :
    let W := fun x => w x * factor b s x
    (-(u/3 + u^2/6 + (3/2:ℝ)^s.card * (∑ j ∈ s, (3/2:ℝ)^(t j).card) * u^2/6)
      ≤ Real.log (mass (fun x => W x * (1-A x/3)) / mass W)) := by
  let C := fun j => (3/2:ℝ)^(t j).card
  have hB : ∀ j ∈ s, val w (b j) ≤ C j * u * mass w := by
    intro j hj
    obtain ⟨v, hv, hmean, heq⟩ := hremove j hj
    rw [heq]
    refine transfer v (factor d (t j)) (b j) u (C j) hv (fun x => (hb j x).1)
      (fun x => (bounds d hd x (t j)).2.1) ?_ hu.1 hmean
    intro x
    have hp : 0 ≤ C j := by unfold C; positivity
    have h := mul_le_mul_of_nonneg_left (bounds d hd x (t j)).1 hp
    unfold C at h
    rw [← mul_pow, show (3/2:ℝ)*(2/3) = 1 by norm_num, one_pow] at h
    exact h
  let W := fun x => w x * factor b s x
  have hW : ∀ x, 0 ≤ W x := by
    intro x
    exact mul_nonneg (hw x) ((show (0:ℝ) ≤ (2/3:ℝ)^s.card by positivity).trans
      (bounds b hb x s).1)
  have hp : 0 < mass W := by
    have h : 0 < mass w * (2/3:ℝ)^s.card :=
      mul_pos hw₀ (by positivity)
    apply h.trans_le
    unfold mass
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (bounds b hb x s).1 (hw x)
  have hq : val W A / mass W ≤ 1 := by
    rw [div_le_iff₀ hp, one_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hW x) (hA x).2
  have hratio : mass (fun x => W x * (1-A x/3)) / mass W =
      1 - val W A / mass W / 3 := by
    have h₁ : mass (fun x => W x * (1-A x/3)) = mass W - val W A / 3 := by
      unfold mass val
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h₁]
    field_simp
  dsimp only
  rw [hratio]
  have hn : 0 ≤ (∑ j ∈ s, C j) := Finset.sum_nonneg (fun j _ => by unfold C; positivity)
  have h := log_bound u (val W A / mass W)
    ((3/2:ℝ)^s.card * (∑ j ∈ s, C j) * u^2 / 3) hu.2 hq (by positivity)
    (conditional_bound w A b s u C hw hw₀ hA hb hu.1 hAv hB)
  change -(u/3 + u^2/6 + (3/2:ℝ)^s.card * (∑ j ∈ s, C j) * u^2/6)
      ≤ Real.log (1 - val W A / mass W / 3)
  linarith only [h]

#print axioms bounds
#print axioms transfer
#print axioms conditional_bound
#print axioms log_bound
#print axioms log_insertion
end Insertion
