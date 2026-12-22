import Critical.TransitArcSwitchRows
import Critical.TransitArcNominalPairs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcSwitchApplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N


private theorem same_integer {M' : ℝ} (hm : M ∈ Icc (N/2) (4*N))
    (hg : 0 < γ) (hM : M = -w.1) (he : M = (⌊A⌋₊:ℝ)+1) (he' : M' = M)
    (u : Gauge W φ m.half B A) (v : Gauge W φ m.half B M')
    (p : u.Shot (-γ*N)) (p' : v.Shot (-γ*N))
    (hx : Trajectory.Body.Safe (d.s.β/2) J M w.2.1)
    (hw : u.Room w) (hv : v.Room (-M,w.2.1,0))
    (hh : ∀ g : Gauge W φ m.half B M, Through (g.sample w.2.1) P (-γ*N) R)
    (hy : -γ*N ≤ -(2*d.s.β)*M) (hl : 0 < M)
    (h₁ : SwitchCovered W φ m.half B J R A)
    (h₂ : Reset.ModeTransfer P m.half M (γ/2) C)
    (h₃ : Meter.AbsoluteCost N D (switchFee γ M) E)
    (ht : SwitchTests W φ m.half B J R N γ C D) :
    Meter.LowChange ν₀ N (fun k => p.harmonic k w)
      (fun k => p'.harmonic k (-M,w.2.1,0)) E := by
  subst M'
  have ha : -γ*N ≤ -(d.s.β/2)*M := by linarith only [hy,mul_pos s.beta hl]
  have hb : -γ*N ≤ -(γ/2*M)/2 := by
    linarith only [mul_le_mul_of_nonneg_left hm.2 hg.le]
  exact switch_compare v hM he hx hw hv p p' (hh v) ha hb h₁ h₂
    (ht hm he u v hx (hh v) p p') h₃

theorem nominal_changes (hm : ∀ᶠ A in atTop, SwitchCovered W φ m.half B J R A)
    (hg : 0 < γ) (hu : γ ≤ 1/4) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (C V : ℝ) :
    ∀ᶠ N in atTop, MassFrame W φ m B J V γ N R κ →
      SwitchTests W φ m.half B J R N γ C ((4*N)^108) →
      ∀ h : StripRange W φ m B J γ N, SwitchChange h V (modePrice κ N/3) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hm.and
    (Reset.mode_transfer P m.half C (half_pos hg) (by linarith only [hu])))
  filter_upwards [eventually_ge_atTop (3*U),switch_price hk hk'] with N hn hc f ht h x he
  let M := -x.w.1
  let u := h.atPoint x
  let v := h.nominal M x.window
  have hh : M = (⌊(x.n:ℝ)⌋₊:ℝ)+1 := by rw [Nat.floor_natCast]; exact he
  have he' : (⌊M⌋₊:ℝ) = M := by
    have hh' : M = (↑(x.n+1) : ℝ) := by push_cast; exact he
    rw [hh',Nat.floor_natCast]
  have ha : U ≤ (x.n:ℝ) := by linarith only [hn,(x.sizes h.large).1]
  have hM : 0 < M := by linarith only [show M = (x.n:ℝ)+1 from he,Nat.cast_nonneg (α:=ℝ) x.n]
  have hx := x.gate
  have hy := f.early x.window.2
  have hs := (f.window x.window).2 hx hx le_rfl le_rfl rfl x.w.2.1.1
    ⟨le_rfl,le_rfl⟩ _ hy
  have hv := (f.safe x.window v (w:=(-M,x.w.2.1,0)) (neg_neg M).symm hx.safe).1.self_of_nhds
  exact same_integer x.window hg rfl hh he' u.gauge v.gauge u.shot v.shot hx.safe
    (h.around x).self_of_nhds hv hs hy hM (hU _ ha).1 (hU _ (ha.trans x.slot.1)).2
    (hc x.window.1) ht

end Batch
end Critical.Shield.Method.Vary
