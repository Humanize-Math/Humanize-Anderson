import Critical.TransitArcResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0

variable {θ : ℕ → ℝ} (k : Grid 4)

theorem harmonic_limit (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ht : Tendsto θ atTop (𝓝[>] 0))
    {D : (ℕ → Ω) → Operator} (z : ℕ → Ω)
    (hd : Tendsto (fun n => (θ n)⁻¹ • (s.potentialAt (s.grid.firstFace y) (w + θ n • v) z -
      s.potentialAt (s.grid.firstFace y) w z)) atTop (𝓝 (D z))) :
    Tendsto (fun n => p.harmonicSecant w v k (θ n) z) atTop
      (𝓝 (p.harmonicResponse h v D k z)) := by
  let f := p.harmonicState h k z
  let u (n : ℕ) := w+θ n • v
  have hn : ∀ᶠ n in atTop, θ n ≠ 0 :=
    (ht.eventually self_mem_nhdsWithin).mono fun n hn => (show 0 < θ n from hn).ne'
  have ht' : Tendsto θ atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hu : Tendsto u atTop (𝓝 w) := by
    simpa [u] using (ht'.smul (tendsto_const_nhds (x:=v))).const_add w
  have hw' := hu.eventually hw
  let X (n : ℕ) := fieldStep (g:=s) (s.grid.firstFace y) w v (θ n) z f
  have hc : Continuous (fun H : Operator => H (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hx : Tendsto X atTop (𝓝 (kineticJet v.2.1 f + D z (f:UnitTorusL2))) :=
    ((hc.tendsto _).comp hd).const_add _
  classical
  let S (n : ℕ) := if g : s.Room (u n) then (g.contact p.bound p.arc).fixedG z else 0
  have he := Wave.secant (S:=S) (F:=f) (e:=torusOperatorMode 1 k) (H:=t₀/(β/2)) ht' hn hx
    (by filter_upwards [hw'] with n g
        dsimp only [S]; rw [dif_pos g]
        exact ((g.contact p.bound p.arc).fixed_spec g.near q.short z).2)
    (by filter_upwards [hw'] with n g
        dsimp only [S]; rw [dif_pos g]
        exact p.harmonic_symmetric g z)
    (by filter_upwards [hw',hn] with n g hg
        dsimp only [S]; rw [dif_pos g]
        exact p.harmonic_step h k z g hg)
  unfold harmonicResponse
  rw [neg_mul,← mul_neg]
  refine (he.const_mul ((α₀ k)^2)).congr' ?_
  filter_upwards [hw'] with n g
  dsimp only [S,harmonicSecant]
  rw [dif_pos g,p.harmonic_eq k g,p.harmonic_eq k h,Meter.diagonal,Meter.diagonal,
    sub_sub_sub_cancel_right,← mul_sub,mul_div_assoc]
  rfl

theorem harmonic_safe_limit (hw : ∀ᶠ u in 𝓝 w, s.Room u) (ht : Tendsto θ atTop (𝓝[>] 0)) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (s.grid.firstFace y)),
      Tendsto (fun n => p.harmonicSecant w v k (θ n) z) atTop (𝓝 (p.harmonicJet h v k z)) := by
  let j := s.grid.firstFace y
  let E := h.safe j
  have he : MeasurableSet E := h.safe_meas p.bound
  have hg : ∀ᵐ z ∂(ν₀).restrict E, h.good j z := by
    filter_upwards [ae_restrict_mem he] with z hz
    exact h.safe_good hz
  have hd := path_differential v hw s.surface_coupled p.bound hg
  have hu : Tendsto (fun n => (w,θ n)) atTop (offsets w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (ht.mono_right nhdsWithin_le_nhds),?_⟩
    filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
    exact (show 0 < θ n from hn).ne'
  filter_upwards [hd _ hu] with z hz
  exact p.harmonic_limit h k hw ht z hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
