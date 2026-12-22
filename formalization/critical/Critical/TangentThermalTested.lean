import Critical.TangentThermalPaired

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalTestedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalTestedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


open Tangent.Even
open Shot.Thermal
local notation "Bloc" => Tangent.Match.Velocity MatrixData
variable {X : Bloc} {p h} {t : ℝ}

theorem PaidBlock.charged (r : p.PaidBlock h σ X K)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    ∃ V : (ℕ → Ω) → Op, StronglyMeasurable V ∧ V =ᵐ[((ν₀).restrict (h.safe j))] (fun z => p.forwardMap h σ z X) ∧
      ∀ u : UnitTorus × UnitTorus,
      Tangent.Even.Bound (((ν₀).restrict (h.safe j))) 128 (fun z => (c₀).S^3 *
        ‖physicalHeatSmoothedKernel (warm_pos (c₀).positive) (V z) u‖) K := by
  let v := forward σ w.2.1.2.1 X
  have hb : StronglyMeasurable (c₀).b.V := by
    have he : s.potentialAt j w = (c₀).b.V := funext fun z => h.potential j z
    rw [← he]
    exact s.potential_meas j w
  have hg := green_meas (c₀) hb
  have hi := insertion_meas (c₀) hb v.2.1
  have ht := h.jet_meas hw p.bound v
  let F z := p.forwardMap h σ z X
  let T z := sandwich (c₀) z v.2.1 (h.jet v s.surface j z)
  have hm : AEStronglyMeasurable T (((ν₀).restrict (h.safe j))) := (hg.aestronglyMeasurable.mul
    (hi.aestronglyMeasurable.add (ht.mul hg.aestronglyMeasurable))).const_smul
      ((-((c₀).base^2)⁻¹:ℝ):ℂ)
  let V := hm.mk T
  have hv : V =ᵐ[((ν₀).restrict (h.safe j))] F := hm.ae_eq_mk.symm.trans ((p.tangentMap_eq h hw v).mono fun _ hz => hz.symm)
  refine ⟨V,hm.stronglyMeasurable_mk,hv,?_⟩
  intro u
  let hs := warm_pos (c₀).positive
  have he : Continuous (fun U : Op => (c₀).S^3 * ‖physicalHeatSmoothedKernel hs U u‖) :=
    continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm
  have hu := r u.1 u.2
  refine ⟨hu.1,(he.comp_stronglyMeasurable hm.stronglyMeasurable_mk).aestronglyMeasurable,?_⟩
  have hf : (fun z => (c₀).S^3 * ‖physicalHeatSmoothedKernel hs (V z) u‖)
      =ᵐ[((ν₀).restrict (h.safe j))] fun z => ‖Start.entry (c₀) F u.1 u.2 z‖ := by
    filter_upwards [hv] with z hz
    rw [hz,Start.entry,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (c₀).positive.le _)]
    rfl
  rw [eLpNorm_congr_ae hf,eLpNorm_norm]
  exact hu.close

theorem PaidBlock.unit (r : p.PaidBlock h σ X K) : 0 ≤ K := (r 0 0).1

theorem PaidBlock.pair (r : p.PaidBlock h σ X K) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    {κ d D : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hu : d ≤ 1) (hD : 0 ≤ D)
    {F G : (ℕ → Ω) → H} {x x' : UnitTorus}
    (hF : ∀ᵐ z ∂(((ν₀).restrict (h.safe j))), Board.LocalLeg (warm_pos (c₀).positive) (F z) x d κ D)
    (hG : ∀ᵐ z ∂(((ν₀).restrict (h.safe j))), Board.LocalLeg (warm_pos (c₀).positive) (G z) x' d κ D) :
    Capped (((ν₀).restrict (h.safe j))) 128 (fun z => (((c₀).S^3:ℝ):ℂ)*⟪F z,p.forwardMap h σ z X (G z)⟫_ℂ)
      ((D*D)*(radialCost hκ * d^4*K)) := by
  obtain ⟨V,hV,hv,hb⟩ := r.charged hw
  refine random_pair (warm_pos (c₀).positive) (by decide : (64:ℕ) ≠ 0) hV (pow_nonneg (c₀).positive.le 3)
    r.unit hb hκ hd hu x x' hD hD ?_
  filter_upwards [hF,hG,hv] with z hf hg he
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨f,g,hf,hg,?_⟩
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (c₀).positive.le _),
    he,hf',hg']

end Optic
end Gauge
end Critical.Shield.Method.Vary

