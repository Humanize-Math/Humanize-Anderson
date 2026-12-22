import PaperAlignment.ShapeSolveRecords
import Critical.TangentFlowHermitian

/-! Reality of the diagonal shape symbol from the actual joint secants. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveRealOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}


open scoped ComplexConjugate
local notation "Space₀" => UnitTorusL2
include hw in
theorem inputJet_symm (hj : j ≤ F.grid.k) (σ : ℝ) (X : Bloc) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), ∀ x y : Space₀,
      ⟪inputJet h σ X j z x,y⟫_ℂ = ⟪x,inputJet h σ X j z y⟫_ℂ := by
  let v := arcDirectionAt σ w.2.1.2.1 X
  let l := X.1
  have hv : v.1 = 0 := rfl
  obtain ⟨t,r,ht,ht',hr,ha⟩ := angular_ray hw v l
  let a := fun k => w + t k • v
  have hc : Chord t (fun k => (r k).val) (fun _ => r₀.val) r₀.val l := by
    rw [show (fun k => (r k).val) = (fun k => r₀.val + t k • l) from funext hr]
    exact Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have hb : Chord t a (fun _ => w) w v :=
    Chord.directional _ (.of_forall ht) ht' tendsto_const_nhds
  have he (k) : (a k).1 = w.1 := by simp [a,hv]
  let d := fun k z => (t k)⁻¹ • ((F.pinned (r k)).potentialAt j (a k) z -
    (F.pinned r₀).potentialAt j w z)
  have hy : ∀ᵐ z ∂(ν₀).restrict (h.safe j), Tendsto (fun k => d k z) atTop
      (𝓝 (h.velocity v z (h.shapeJet φ ψ v l z) j)) := by
    filter_upwards [ae_restrict_of_ae (shape_velocity (rᵦ := fun _ => r₀)
      h ha (fun _ => h) he (fun _ => rfl) hc hb hj),ae_restrict_mem (h.safe_meas hj)] with z hz hs
    exact (hz hs).vel
  filter_upwards [hy] with z hz
  intro x y
  have hp (f : Space₀) := ((ContinuousLinearMap.apply ℂ Space₀ f).continuous.tendsto _).comp hz
  refine tendsto_nhds_unique ((hp x).inner tendsto_const_nhds) ?_
  refine (tendsto_const_nhds.inner (hp y)).congr (fun n => ?_)
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,d]
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    ← Complex.coe_smul,← Complex.coe_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,
    inner_sub_left,inner_sub_right,Room.potential_symm,Room.potential_symm]

include hw in
theorem shape_records_real (hj : j ≤ F.grid.k) (σ : ℝ) (X : Bloc) (t : ℝ) (k : I) :
    conj (Cubic.avg ν₀ (shapeRecords h σ X j t k k).tangent) =
      Cubic.avg ν₀ (shapeRecords h σ X j t k k).tangent := by
  have hs := (ae_restrict_iff' (h.safe_meas hj)).mp (inputJet_symm h hw hj σ X)
  rw [Cubic.avg,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hs] with z hz
  change conj (Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) k k) =
    Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) k k
  rw [Cubic.marked,Cubic.tested]
  by_cases he : z ∈ h.safe j
  · simp only [Set.indicator_of_mem he]
    rw [inner_conj_symm,Cubic.drive,inner_neg_right,inner_neg_left,
      inner_add_left,inner_add_right,hz he,Cubic.gradient_symmetric]
  simp [Set.indicator_of_not_mem he]


include hw in
theorem scalar_shape_actual (hj : j ≤ F.grid.k) (σ : ℝ) (X : Bloc) (b : ℝ) :
    ‖Cubic.avg ν₀ (shapeRecords h σ X j b 0 0).tangent‖ =
      |Cubic.paired ν₀ (shapeRecords h σ X j b) 0| := by
  rw [Cubic.paired,TwoLoop.Return.Difference.Fourth.even_zero]
  let z := Cubic.avg ν₀ (shapeRecords h σ X j b 0 0).tangent
  have hh : starRingEnd ℂ z = z := shape_records_real h hw hj σ X b 0
  have hi : z.im = 0 := by
    have hu := congrArg Complex.im hh
    rw [Complex.conj_im] at hu
    linarith
  have he : (z.re:ℂ) = z := Complex.ext rfl hi.symm
  exact (congrArg norm he.symm).trans (Complex.norm_real _)

end ShapeGauges
end Critical.Shield.Method.Vary
