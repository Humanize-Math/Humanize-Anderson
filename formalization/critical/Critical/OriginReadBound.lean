import Critical.OriginEnergy
import Critical.OriginField
import Critical.BornMeasurement
import Critical.OriginObserved

/-! Identification of the centered complex residual with the real
constant observable minus the centered cubic polynomial. -/
noncomputable section
namespace Critical.Tangent.Origin
open PAM4D FixedMass MeasureTheory Modes Readout
open Trajectory (probeValue centeredRead)
open Trajectory.FirstContact Trajectory.FirstContact.Outer
open Match TwoLoop.Return
open scoped FixedMass InnerProductSpace
local instance originReadBoundInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {Q : KineticMatrix} {β c g a b ε ℓ t D : ℝ} (y : Contact Ω β)
local notation "μ" => (P : Measure Ω)

theorem read_center (z : Ω) :
    ((Match.constantMode y z - ∫ u, Match.constantMode y u ∂μ : ℝ):ℂ) =
    centeredRead P (probeValue y.field 0) z := by
  have he (v) : probeValue y.field 0 v = (Match.constantMode y v : ℂ) := by
    apply mul_left_cancel₀ (show (y.S:ℂ) ≠ 0 by exact_mod_cast y.positive.ne')
    exact y.entry_re v
  unfold centeredRead
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.ofReal_sub]

theorem read_field (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (ht : (ε*ℓ)^2 = y.S) (hg : 0 < g) :
    field W φ hQ ε ℓ c g a b 0 = diagValue φ W i hQ y.S g (g^2) c 0 := by
  have he : i.ε = ε * Real.exp (-(0:ℝ)) := by simpa using hi
  rw [field,wave_eq W hQ (slide_eps he)]
  simp only [wave,zero_mul,zero_div,add_zero,ht,Real.sqrt_sq hg.le]

theorem read_bound (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ)
    (hi : i.ε = ε) (ht : (ε*ℓ)^2 = y.S) (hg : 0 < g)
    (hd : 0 ≤ D) (hv : ∀ z, ‖y.b.V z‖ ≤ D) (hp : 0 ≤ t)
    (hs : (∫ z, ‖centeredRead P (probeValue (remainder φ W i y g c) 0) z‖^2 ∂μ) ≤ t^2) :
    SquareBound μ (fun z => ((Match.constantMode y z - ∫ u, Match.constantMode y u ∂μ : ℝ):ℂ) -
        centeredField W φ hQ ε ℓ c g a b 0 z) t := by
  simp_rw [read_center y]
  refine ⟨hp,?_,?_⟩
  · have hm : 0 < (ε*ℓ)^2 := ht.symm ▸ y.positive
    obtain ⟨h₁,h₂⟩ := diagonal_int 0 y hd hv P
    have h₃ := centered_int (a:=a) (w:=b) (c:=c) (g:=g) (h:=0) (φ:=φ) W hQ hm
    have h₄ := field_int (a:=a) (w:=b) (c:=c) (g:=g) (h:=0) (φ:=φ) W hQ hm
    refine ((h₂.const_mul 2).add (h₃.const_mul 2)).mono' ?_ ?_
    · unfold centeredField centeredRead
      exact ((h₁.sub (integrable_const _)).sub
        (h₄.sub (integrable_const _))).norm.aestronglyMeasurable.pow 2
    filter_upwards with z
    let x := centeredRead P (probeValue y.field 0) z
    let v := centeredField W φ hQ ε ℓ c g a b 0 z
    change ‖‖x-v‖^2‖ ≤ 2*‖x‖^2+2*‖v‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x v) 2).trans ?_
    linarith only [sq_nonneg (‖x‖-‖v‖)]
  · unfold centeredField
    rw [read_field W φ i y hQ hi ht hg]
    simp_rw [error_center φ W i 0 y hQ hy hd hv g c]
    exact hs

end Critical.Tangent.Origin
