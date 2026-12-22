import PaperAlignment.ShapeChordPolyTrial
import PaperAlignment.ShapeChordPolyDerivative

/-! A countable dense set identifies the two continuous cubic versions.
No joint exceptional set for arbitrary original versions is used. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolyDenseOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Set RealAxis.HeatSymbol Shield.Alarm.Mass
open Critical.Shape (sample_segment shapeNoise)
open TwoLoop.Return.FinitePart
open Critical.Shield.Method.Vary.ShapeGauges
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  (g c a : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {Q : KineticMatrix}
  (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ)
local notation "μ" => (P : Measure Ω)
local notation "k₀" => y.a.shortGreen y.s
local notation "ρ" => segment φ ψ t ht
local notation "d₀" => freeNoise (ρ) W i g
local notation "d₁" => freeNoise φ W i g
local notation "d₂" => freeNoise ψ W i g
local notation "series₀" => Critical.Shield.Method.Vary.ShapeGauges.Six.series φ ψ W i hQ y.S g
  (c-t*(a/y.S)) (a/y.S)

include hy in
theorem field_dense :
    ∀ᵐ z ∂μ, ∀ s ∈ Icc (0:ℝ) 1, Six.eval ((series₀) z) s =
      shapePolynomial (ρ) φ ψ W i y g c a (s-t) z := by
  let T := Icc (0:ℝ) 1
  letI : Nonempty T := ⟨⟨t,ht⟩⟩
  let r := TopologicalSpace.denseSeq T
  filter_upwards [ae_all_iff.mpr fun k =>
    field_polynomial φ ψ W i y g c a ht hQ hy (r k).property] with z hz
  let F : T → ℂ := fun s => Six.eval ((series₀) z) s.val
  let G : T → ℂ := fun s => shapePolynomial (ρ) φ ψ W i y g c a (s.val-t) z
  have hf : Continuous F :=
    (continuous_iff_continuousAt.mpr fun x =>
      (Six.speed_eq ((series₀) z) x).continuousAt).comp continuous_subtype_val
  have hg : Continuous G :=
    (motion_continuous (k₀) ((d₀) z) (massDrift c) ((d₂) z-(d₁) z)
      (massDot y.S a)).comp (continuous_subtype_val.sub continuous_const)
  have he : F = G := (TopologicalSpace.denseRange_denseSeq T).equalizer hf hg (funext hz)
  exact fun s hs => congrFun he ⟨s,hs⟩

include hy in
theorem field_derivative :
    shapeTrial (ρ) φ ψ W i y g c a =ᵐ[μ] fun z => Six.speed ((series₀) z) t := by
  filter_upwards [field_dense φ ψ W i y g c a ht hQ hy] with z hz
  have hv := (shape_deriv (ρ) φ ψ W i y g c a z t).hasDerivWithinAt.congr hz (hz t ht)
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) t ht
  exact (hv.derivWithin hu).symm.trans
    ((Six.speed_eq ((series₀) z) t).hasDerivWithinAt.derivWithin hu)

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end