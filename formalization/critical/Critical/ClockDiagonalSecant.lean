import Critical.ClockDiagonalStep

/-! On the safe event the entire change after freezing the reference is the physical insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalSecantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y


open Tangent
variable {v : Input} {θ : ℕ → ℝ} (k : Grid 4)

def modeSecant (v : Input) (k : Grid 4) (u : ℝ) (z : ℕ → Ω) :=
  (p.observedMode k (w+u • v) z - p.fixedMode h v k u z)/u

theorem mode_limit (hw : ∀ᶠ u in 𝓝 w, g.Room u) (ht : Tendsto θ atTop (𝓝[>] 0))
    {D : (ℕ → Ω) → Operator} (z : ℕ → Ω)
    (hd : Tendsto (fun n => (θ n)⁻¹ • (g.potentialAt (g.grid.firstFace y) (w + θ n • v) z -
      g.potentialAt (g.grid.firstFace y) w z)) atTop (𝓝 (D z))) :
    Tendsto (fun n => p.modeSecant h v k (θ n) z) atTop (𝓝 (p.speedMode h v D k z)) := by
  let f := p.modeState h k z
  let a := kinetic w.2.1
  let b := kinetic v.2.1
  let b' (n : ℕ) := a+θ n • b
  let u (n : ℕ) := w+θ n • v
  have hn : ∀ᶠ n in atTop, θ n ≠ 0 :=
    (ht.eventually self_mem_nhdsWithin).mono fun n hn => (show 0 < θ n from hn).ne'
  have ht' : Tendsto θ atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hu : Tendsto u atTop (𝓝 w) := by
    simpa [u] using (ht'.smul (tendsto_const_nhds (x:=v))).const_add w
  have hw' := hu.eventually hw
  let X (n : ℕ) := fieldStep (g:=g) (g.grid.firstFace y) w v (θ n) z f
  let Y (n : ℕ) := screenStep y w v (θ n) f
  have hc : Continuous (fun H : Operator => H (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hx : Tendsto X atTop (𝓝 (kineticJet v.2.1 f + D z (f:UnitTorusL2))) :=
    ((hc.tendsto _).comp hd).const_add _
  have hy : Tendsto Y atTop (𝓝 (screenJet t₀ a b (f:UnitTorusL2))) :=
    (hc.tendsto _).comp ((hasDerivAt_iff_tendsto_slope.mp
      (screen_jet (Mass.pos y) (room_small h) b)).comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht',hn⟩))
  have hb : Tendsto (fun n => refSum t₀ (b' n) k) atTop (𝓝 (refSum t₀ a k)) := by
    have h₀ : ‖a+(0:ℝ) • b‖ ≤ 1/8 := by simpa [a] using (room_small h).le
    simpa only [zero_smul,add_zero] using
      (Frozen.ref_deriv (Mass.pos y) a b 0 k h₀).continuousAt.tendsto.comp ht'
  have hf := ht'.eventually (Frozen.secure_near (p.mode_frame h).1 (room_small h) b)
  classical
  let S (n : ℕ) := if h₁ : g.Room (u n) then
    reaction (h₁.contact p.bound p.arc).b t₀ (b' n) z else 0
  let Q (n : ℕ) := reaction (c₀).b t₀ (b' n) z
  have he := Wave.difference (S:=S) (Q:=Q) (F:=f) (e:=torusOperatorMode 1 k) (H:=t₀/β)
    ht' hn hb hx hy
    (by filter_upwards [hw'] with n h₁
        dsimp only [S]; rw [dif_pos h₁]
        exact (((p.mode_frame h₁).1.solve z).2))
    (hf.mono fun _ h₁ => (h₁.solve z).2)
    (by filter_upwards [hw'] with n h₁
        dsimp only [S]; rw [dif_pos h₁]
        exact (p.mode_frame h₁).1.symmetric z)
    (hf.mono fun _ h₁ => h₁.symmetric z)
    (by filter_upwards [hw',hn] with n h₁ h₂
        dsimp only [S]; rw [dif_pos h₁]
        exact p.full_step h k z h₁ h₂)
    (by filter_upwards [hf,hn] with n h₁ h₂
        exact p.frozen_step h k z h₂ h₁)
  refine he.congr' ?_
  filter_upwards [hw'] with n h₁
  dsimp only [modeSecant]
  dsimp only [S]
  rw [dif_pos h₁,p.mode_read h₁]
  rfl

theorem safe_limit (hw : ∀ᶠ u in 𝓝 w, g.Room u) (ht : Tendsto θ atTop (𝓝[>] 0)) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (g.grid.firstFace y)),
      Tendsto (fun n => p.modeSecant h v k (θ n) z) atTop (𝓝 (p.actualMode h v k z)) := by
  let j := g.grid.firstFace y
  let E := h.safe j
  have he : MeasurableSet E := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict E, h.good j z := by
    filter_upwards [ae_restrict_mem he] with z hz
    exact h.safe_good hz
  have hd := path_differential v hw g.surface_coupled p.bound hg
  have hu : Tendsto (fun n => (w,θ n)) atTop (offsets w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (ht.mono_right nhdsWithin_le_nhds),?_⟩
    filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
    exact (show 0 < θ n from hn).ne'
  filter_upwards [hd _ hu] with z hz
  exact p.mode_limit h k hw ht z hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
