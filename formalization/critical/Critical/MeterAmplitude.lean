import Critical.AnnulusFrozenRelative
import Critical.MeterScores

/-! A perturbation of both the physical kinetic operator and its
screening symbol. Auxiliary fields at the given stage are identical. -/
noncomputable section
namespace Critical.Shield.Method

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open VaryMatrix
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000

variable {Z : Type} [MeasurableSpace Z] {β τ N : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)

private def two_tests (a b : Choice Z) (z : Z) : Choice Bool where
  F i y := if i = true then a.F z y else b.F z y
  measurable := Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((a.measurable.comp measurable_prodMk_left).comp measurable_snd)
    ((b.measurable.comp measurable_prodMk_left).comp measurable_snd)
  range i y := by
    split
    · exact a.range _ _
    · exact b.range _ _

private theorem adjusted {t E L : ℝ} (a b : Choice Z) (z : Z)
    (η : Z → C(UnitTorus,ℝ)) (ht : 0 < t) (hl : 0 ≤ L) (hs : Switch L)
    (he : ∀ y, |a.F z y - b.F z y| ≤ E) (x : UnitTorus) :
    |a.mask m.d ht η z x - b.mask m.d ht η z x| ≤ 2*L*E := by
  let c := two_tests a b z
  let ξ : Bool → C(UnitTorus,ℝ) := fun _ => η z
  have hh := c.mask_diff m.d ht ξ (u := true) (v := false)
    (x := x) (E := E) hs hl rfl (fun y _ => he y)
  exact hh

theorem mask_change (n : ℝ) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Z) (η : Z → C(UnitTorus,ℝ)) {G H : KineticMatrix}
    (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8)) (d e : Sample Z),
    d.ref.D = (matrixKinetic G hG).D → e.ref.D = (matrixKinetic H hH).D →
    (‖d.V z‖ ≤ M ∧ Screen.Lower (matrixHeat G hG)
      (Screen.form (d.A z)) (r.t (k+1)) (10*s.δ)) →
    (‖e.V z‖ ≤ M ∧ Screen.Lower (matrixHeat H hH)
      (Screen.form (e.A z)) (r.t (k+1)) (10*s.δ)) →
    ∀ {ε : ℝ}, 0 ≤ ε → (∀ i j, |G i j - H i j| ≤ ε) → ‖d.V z - e.V z‖ ≤ ε →
    ‖Screen.multiplication ((m.test r (matrixHeat G hG) n k d).mask m.d
        (Real.sqrt_pos.mpr (r.pos (k+1))) η z) -
      Screen.multiplication ((m.test r (matrixHeat H hH) n k e).mask m.d
        (Real.sqrt_pos.mpr (r.pos (k+1))) η z)‖ ≤ C*ε := by
  obtain ⟨L,hL,hS⟩ := switch_exists
  have ht := r.pos (k+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) s.pos
  have hH := m.pos
  let D := 7 * budget (r.t (k+1)) (10*s.δ) M
  have hD : 0 ≤ D := by unfold D budget; positivity
  let C := 2*L*((L/m.H+L/(10*s.δ))*(D*(2*m.H+1+6*(10*s.δ))))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro z η G H hG hH' d e hd' he' hd₀ he₀ ε he h hv
  have h₁ := Frozen.compare hd s.small ht hG hH' hd' he' he₀.2 he h hv he₀.1
  have h₂ := Frozen.compare hd s.small ht hH' hG he' hd' hd₀.2 he
    (fun i j => by rw [abs_sub_comm]; exact h i j) (by rwa [norm_sub_rev]) hd₀.1
  apply multiplication_variation _ _ (mul_nonneg hC he)
  intro x
  have hs : ∀ y, |(m.test r (matrixHeat G hG) n k d).F z y -
      (m.test r (matrixHeat H hH') n k e).F z y| ≤
      (L/m.H+L/(10*s.δ))*(ε*D*(2*m.H+1+6*(10*s.δ))) := by
    intro y
    rw [m.test_on_gap r _ n k d z hd₀.2,m.test_on_gap r _ n k e z he₀.2]
    have hu := (Frozen.above hd s.small _).lower ht hd₀.2
    have hu' := (Frozen.above hd s.small _).lower ht he₀.2
    have heq : ε*D = 7*(ε*budget (r.t (k+1)) (10*s.δ) M) := by unfold D; ring
    rw [heq]
    exact decision_change ht hd (heq ▸ mul_nonneg he hD) hu hu' h₁ h₂
      (m.probes _) m.pos hL.le hS (m.width.B*Real.sqrt (r.t (k+1)))
      (m.C*n*Real.sqrt (r.t (k+1))) y
  exact (m.adjusted _ _ z η (Real.sqrt_pos.mpr ht) hL.le hS hs x).trans_eq
    (by unfold C; ring)

end Critical.Shield.Method
