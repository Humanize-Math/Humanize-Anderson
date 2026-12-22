import Critical.OriginVelocityDrive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovPatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovPatchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}

namespace Drive
variable (d : Drive s w v)



theorem price_shift (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hf : Probe σ x f) (hg : Probe σ x' g) (hx : dist x x' ≤ L*σ) :
    let a := d.home.readTape hj hy
    let V := Outer.Residual.entry a (d.primary j) (d.velocity j E) f g
    let S := d.sketch a x x' (L*σ) (σ^2*magnitude J K β) f g
    RMS (Seed.product P) (fun z => V z-S (d.localTrace j x (L*σ) z))
      (σ^2*priceRare J K C β κ L τ) := by
  intro a V S
  let R := L*σ
  have hs := h.frame.lower
  have hr := mul_le_mul_of_nonneg_right h.radius hs.le
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 8*σ) hr
  have hq : 0 ≤ σ^2*magnitude J K β := mul_nonneg (sq_nonneg _) (magnitude_nn h.cost)
  refine h.frame.local_rare ((h.meas _ _).sub ((d.sketch_meas a x x' R _ f g).comp
    (d.localTrace_meas j x R))) h.cost hE.compl ht hp ?_ ?_
  · filter_upwards [h.size hf hg] with z hz
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hz (d.sketch_norm a x x' R hq f g _))
  have hl := d.local_recover hw hj hA
  filter_upwards [(ae_restrict_iff' (d.home.safe_meas hj)).mp hl,d.velocity_eq hw hj hE he,
    h.bound] with z hz hz' hu he'
  have hmem : z ∈ E := not_not.mp he'
  rw [indicator_of_mem hmem] at hz'
  let u := d.primary j z
  let t := d.localTrace j x R z
  let U := d.velocity j E z
  change m.cost s.grid ⌊A⌋₊ j ≤ R at hc
  have hv (l : H) (hi : Inside l x (10*R)) : a.b.V u l = a.b.V (t 0) l := by
    refine m.interior_action d.home.data.i s.grid B d.home.data.c d.home.data.kinetic
      d.home.symbol s.rolling_good.2.1.1 j hA j ?_ l hi
    intro k v hv'
    exact Alarm.splice_inner hR (d.trace j z 0) k v
      (Metric.closedBall_subset_closedBall (by linarith only [hc,hR] :
        10*R + m.cost s.grid ⌊A⌋₊ j ≤ 12*R) hv')
  have hd : d.derivative t (localState a (t 0) x' R g) = U (localState a (t 0) x' R g) := by
    refine (hz (he hmem) x R hR hc _ (inside_expand (localState_inside (t 0) hg hr hs)
      (by change dist x x' + R/4 ≤ 10*R; change dist x x' ≤ R at hx; linarith only [hR,hx]))).trans ?_
    exact congrArg (fun M : Op => M (localState a (t 0) x' R g)) hz'.symm
  have hS : S t = stencil a U (t 0) x x' R f g := by
    unfold S sketch
    dsimp only
    rw [hd]
    exact if_pos (h.frame.stencil_size (R:=R) (t 0) hu hf hg)
  change ‖variation a U u f g-S t‖ ≤ _
  rw [hS]
  exact h.frame.variation_error u (t 0) hu hf hg hr
    (fun l h₀ => hv l (h₀.mono (by linarith only [hR])))
    (fun l h₀ => hv l (inside_expand h₀ (by change dist x x' ≤ R at hx; linarith only [hR,hx])))

end Drive
end Gauge
end Critical.Shield.Method.Vary

