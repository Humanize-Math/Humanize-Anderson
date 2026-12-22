import PaperAlignment.FixedJet

/-! On the safe event the actual difference quotient approaches the
fixed-reference quadratic form, at any common admissible reference. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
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
variable (hb : Allows β w b) {v : Input} {θ : ℕ → ℝ} (k : Grid 4)

theorem fixed_screen_limit (hw : ∀ᶠ u in 𝓝 w, g.Room u) (hc : ∀ᶠ u in 𝓝 w, Allows β u b)
    (ht : Tendsto θ atTop (𝓝[>] 0))
    {D : (ℕ → Ω) → Operator} (z : ℕ → Ω)
    (hd : Tendsto (fun n => (θ n)⁻¹ • (g.potentialAt (g.grid.firstFace y) (w + θ n • v) z -
      g.potentialAt (g.grid.firstFace y) w z)) atTop (𝓝 (D z))) :
    Tendsto (fun n => p.testSecant b w v k (θ n) z) atTop
      (𝓝 (p.testDifferential h hb v D k z)) := by
  let f := p.testVector h hb k z
  let u (n : ℕ) := w+θ n • v
  have hn : ∀ᶠ n in atTop, θ n ≠ 0 :=
    (ht.eventually self_mem_nhdsWithin).mono fun n hn => (show 0 < θ n from hn).ne'
  have ht' : Tendsto θ atTop (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hu : Tendsto u atTop (𝓝 w) := by
    simpa [u] using (ht'.smul (tendsto_const_nhds (x:=v))).const_add w
  have hw' := hu.eventually hw
  let X (n : ℕ) := fieldStep (g:=g) (g.grid.firstFace y) w v (θ n) z f
  have hc' : Continuous (fun H : Operator => H (f:UnitTorusL2)) :=
    continuous_id.clm_apply continuous_const
  have hx : Tendsto X atTop (𝓝 (kineticJet v.2.1 f + D z (f:UnitTorusL2))) :=
    ((hc'.tendsto _).comp hd).const_add _
  have hw'' := hu.eventually hc
  classical
  let S (n : ℕ) := if h₁ : g.Room (u n) then
    reaction (h₁.contact p.bound p.arc).b t₀ (kinetic b) z else 0
  have he := Wave.secant (S:=S) (F:=f) (e:=torusOperatorMode 1 k) (H:=2*(t₀/β))
    ht' hn hx
    (by filter_upwards [hw',hw''] with n h₁ h₂
        dsimp only [S]; rw [dif_pos h₁]
        exact ((p.secure_read h₁ h₂).solve z).2)
    (by filter_upwards [hw',hw''] with n h₁ h₂
        dsimp only [S]; rw [dif_pos h₁]
        exact (p.secure_read h₁ h₂).symmetric z)
    (by filter_upwards [hw',hw'',hn] with n h₁ h₂ ht
        dsimp only [S]; rw [dif_pos h₁]
        exact p.fixed_screen_step h hb k z h₁ h₂ ht)
  have he' := he.const_mul ((refSum t₀ (kinetic b) k)^2)
  rw [mul_neg,←neg_mul] at he'
  refine he'.congr' ?_
  filter_upwards [hw'] with n h₁
  dsimp only [testSecant,S]
  rw [dif_pos h₁,p.atMatrix_eq h₁,p.atMatrix_eq h,ordinary,ordinary,
    Meter.diagonal,Meter.diagonal,sub_sub_sub_cancel_right,←mul_sub,mul_div_assoc]
  rfl

theorem fixed_screen_safe (hw : ∀ᶠ u in 𝓝 w, g.Room u) (hc : ∀ᶠ u in 𝓝 w, Allows β u b)
    (ht : Tendsto θ atTop (𝓝[>] 0)) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (g.grid.firstFace y)),
      Tendsto (fun n => p.testSecant b w v k (θ n) z) atTop (𝓝 (p.testActual h hb v k z)) := by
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
  exact p.fixed_screen_limit h hb k hw hc ht z hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
