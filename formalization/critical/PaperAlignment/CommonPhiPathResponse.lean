import PaperAlignment.CommonPhiPathJet
import PaperAlignment.CommonPhiPathSchedule
import PaperAlignment.CommonPhiPathKernel
import Critical.AnnulusAtlasMoments

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiPathResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "μ" => Method.supply P
local notation "Q₀" => normalProduct (Seed.product P)

open Tangent.Match Lifts
open Alarm Method
open scoped ScoreNoise ContinuousMap ENNReal
open Tangent.Cylindrical
set_option synthInstance.maxHeartbeats 150000
local instance commonPhiPathResponseRealSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance commonPhiPathResponseRealBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]



open Tangent Tangent.Cylindrical.Channel
namespace AnchorSite
variable {i : Cutoff} {θ ρ : ℝ} (p : AnchorSite a i x Gₐ)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))

attribute [local instance] Rotation.meas
variable {p} {j : ℕ} (u : p.Rotation j) (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

theorem Rotation.average_moment :
    MemLp ((u.b.motion W u.d).average (u.ν : Measure u.Γ)) 128 (P₀) := by
  simpa only [Nat.cast_ofNat] using
    u.b.moment W u.d (ρ:=(u.ν : Measure u.Γ)) (k:=128) (by decide)
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Rotation.compressed_price (z : ℕ → Ω) :
  let r := p.interior.phiPlane p.lower p.upper p.matrix
  let y := (p.interior.allowed.phiView p.matrix hj hs).onSource W
  let J := Region.compressed y.resolved (r.sheet hj).rate
  ‖J z‖ ≤ r.transportPrice j s := by
  intro r y J
  exact ((Gauge.Shot.MotionData.sandwich (y.resolved z)).opNorm_comp_le
    ((r.sheet hj).rate z)).trans (mul_le_mul ((Gauge.Shot.MotionData.sandwich_bound _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (y.bound z) 2)) ((r.sheet hj).rate_bound z)
      (norm_nonneg _) (sq_nonneg _))

private theorem dominated_add {Z E F : Type} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure Z} (T : Z → F) (J : Z → E →L[ℝ] F) (X : Z → E) {C : ℝ}
    (hT : ∃ f : Z → ℝ, MemLp f 128 ν ∧ ∀ z, ‖T z‖ ≤ f z)
    (hJ : ∀ z, ‖J z‖ ≤ C) (hX : MemLp X 128 ν) :
    ∃ f : Z → ℝ, MemLp f 128 ν ∧ ∀ z, ‖T z + J z (X z)‖ ≤ f z := by
  obtain ⟨f,hf,hb⟩ := hT
  refine ⟨fun z => f z + C * ‖X z‖,hf.add (hX.norm.const_mul C),?_⟩
  intro z
  exact (norm_add_le _ _).trans (add_le_add (hb z) (((J z).le_opNorm (X z)).trans
    (mul_le_mul_of_nonneg_right (hJ z) (norm_nonneg _))))

/-- Domination refers to all samples of the original Gaussian sequence.
No restriction to the survival event enters here. -/
theorem Rotation.response_dominated (X : Bloc) :
    ∃ f : (ℕ → Ω) → ℝ, MemLp f 128 (P₀) ∧ ∀ z, ‖u.response hj hs θ X z‖ ≤ f z := by
  let r := p.interior.phiPlane p.lower p.upper p.matrix
  let y := (p.interior.allowed.phiView p.matrix hj hs).onSource W
  let v := Method.Vary.forward (rad 0) x.2.1 X
  have hw : -(input i.length x).1 < n+2 := by
    change - -i.length < n+2
    rw [neg_neg]
    exact p.upper
  let T (z : ℕ → Ω) := y.motion z (Prescribed.velocity n θ X) (r.jet j v a.surface (restore W z))
  let J := Region.compressed y.resolved (r.sheet hj).rate
  let A := (u.b.motion W u.d).average (u.ν : Measure u.Γ)
  obtain ⟨f,hf,hd⟩ := r.restored_dominates hw hj v
  have ht : ∃ f : (ℕ → Ω) → ℝ, MemLp f 128 (P₀) ∧ ∀ z, ‖T z‖ ≤ f z :=
    y.motion_dominated (Prescribed.velocity n θ X)
      (fun z => p.interior.allowed.phiBounded p.matrix hj (restore W z)) hf hd
  exact dominated_add T J A (ν:=P₀) (C:=r.transportPrice j s) ht
    (Rotation.compressed_price (p:=p) hj hs) u.average_moment

theorem Rotation.size128_finite (hρ : 0 < ρ) (hr : ρ < 1/32) (X : Bloc) :
    u.size128 hj hs θ hρ hr X ≠ ⊤ := by
  obtain ⟨f,hf,hb⟩ := u.response_dominated (θ:=θ) hj hs X
  exact PointKernel.entry_sup_finite p.matrix s hρ hr hf (.of_forall hb)

/-- The supremum over heat kernel centers is finite at every mesh layer. -/
theorem finite_schedule (fit : Tangent.Radii.Fit n n θ) (hβ : β ≤ 1/100)
    (hρ : 0 < ρ) (hr : ρ < 1/32) (R : p.Rotations θ) :
    FiniteSchedule fit hβ hρ hr R := by
  intro j _ X
  let h := path_schedule (a:=a) fit hβ j
  exact (R j X).size128_finite h.bound h.arc hρ hr X

end AnchorSite
end Critical.Shield.Prescribed
