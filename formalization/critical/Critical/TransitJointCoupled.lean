import Critical.TransitJointRapid
import Critical.TransitJointProduct

/-! The displacement bound is fixed before the cutoff filters are
multiplied. At each upper record the same corrected mass serves both
measurement horizons and the comparison of the two laws. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitJointCoupledInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath

variable {rates : Contact.Rates} {u : ℝ}

variable {e : TailRange}

variable {H ρ : ℝ} {t : Launch W i b}
open Critical.Shooting

variable {R U : ℝ}


open Trajectory.Body.Link

def CoupledLaw (J : ℝ) (a₀ : ℕ → Record.Box → Record.Box → ℝ) (n : ℕ) (w y : Record.Box) (C ρ : ℝ) : Prop :=
  let v := p.installed f A z J
  let V := Seed.copy W 0
  let x := a₀ n w y
  ∀ hx : |x| ≤ v.L*Real.exp (2*scale n),
    let a : Record.Point (scale n) v.L := { v.point n y with c := x, mass := hx }
    RealAxis.Resets φ V ((v.point n w).law φ V) (a.law φ V) (scale n) C ρ

def RapidLaw (J κ : ℝ) : Prop :=
  let v := p.installed f A z J
  ∀ D > (0:ℝ), ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ 20*ρ ≤ 1 ∧
  ∀ᶠ l in atTop, ∀ {w y : Record.Box},
    v.ShortClock (v.point (l+1) w) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) w) l →
    v.ShortClock (v.point (l+1) y) → v.Started φ W d B s m ((3/2)*b.B) (v.point (l+1) y) l →
    Ends (d.s.β/2) D (l+1) w y → FastClose κ (l+1) w y →
      v.PairAdjustment φ W d B s m J (4*(2*b.B)) l w y →
        p.CoupledLaw f A z J (v.align φ W d B s m) (l+1) w y C ρ

def Coupled (J u U κ C ρ : ℝ) (a₀ : ℕ → Record.Box → Record.Box → ℝ) (l : ℕ) : Prop :=
  let v := p.installed f A z J
  ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u), ∀ a a' : ℝ, |a| ≤ U → |a'| ≤ U →
    let w := v.record t.1 ((v.plan t.1).base + t.1.width*a)
    let y := v.record t.2 ((v.plan t.2).base + t.2.width*a')
    FastClose κ (l+1) (w (l+1)) (y (l+1)) →
      v.IntervalTest φ W d B s m J (4*(2*b.B)) a₀ w y (l+1) l l ∧
      (∀ j, l ≤ j → j ≤ l+1 → v.IntervalTest φ W d B s m J (4*(2*b.B)) a₀ w y (l+1) (l+1) j) ∧
      p.CoupledLaw f A z J a₀ (l+1) (w (l+1)) (y (l+1)) C ρ

variable {p f A z} {κ C : ℝ}

theorem JointRecord.coupled (h : p.JointRecord f A z J u U)
    (hU : 0 < U) (hp : (p.installed f A z J).SinglePath u)
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j)
    (ha : p.RapidPairs f A z J κ) (hr : p.RapidLaw f A z J κ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ 20*ρ ≤ 1 ∧ ∀ᶠ j in atTop, p.Coupled f A z J u U κ C ρ ((p.installed f A z J).align φ W d B s m) j := by
  let v := p.installed f A z J
  obtain ⟨D,_,hD,_,he⟩ := hp.propagate hU
  obtain ⟨C,ρ,hC,hρ,hs,hreset⟩ := hr D hD
  refine ⟨C,ρ,hC,hρ,hs,?_⟩
  have hc := hp.defect hU (show 0 < 2*(d.s.β/2)/1000 by have := s.beta; positivity)
  have hf : Tendsto Prod.fst (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_fst
  have hs : Tendsto Prod.snd (Cutoff.approach u ×ˢ Cutoff.approach u)
      (Cutoff.approach u) := tendsto_snd
  filter_upwards [h,hseg,he,hc,ha D hD,hreset,scale_tendsto.eventually
    (eventually_ge_atTop (1:ℝ))] with j hj hseg hv hc' hfix hlaw hN
  have hg := ((v.model φ (Seed.copy W 0)).diverges (u := u)).eventually
    (eventually_gt_atTop (j+1))
  have hall := hj.and (hv.and (hc'.and hg))
  filter_upwards [hf.eventually hall,hs.eventually hall] with t
    ⟨hw,hi,hclock,hx⟩ ⟨hy,hi',hclock',hx'⟩
  intro a a' hx₀ hx₁ w y hfast
  change j+1 < t.1.last at hx
  change j+1 < t.2.last at hx'
  have hend : Ends (d.s.β/2) D (j+1) (w (j+1)) (y (j+1)) :=
    ends hD.le ((hi a hx₀).matrix_bound hD (Nat.le_succ _) hx)
      ((hi' a' hx₁).matrix_bound hD (Nat.le_succ _) hx')
      (hclock a hx₀ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx⟩))
      (hclock' a' hx₁ (j+1) (Finset.mem_Ico.mpr ⟨Nat.le_succ _,hx'⟩))
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw a hx₀
  obtain ⟨hy₁,hy₂,hy₃⟩ := hy a' hx₁
  have hm := hfix hw₁ hw₂ hy₁ hy₂ hend hfast
  exact ⟨hm.lower_reading hseg hN z.pos hy₁ hw₃ hy₃,
    fun j _ _ => hm.equal_reading hseg hN z.pos hy₁ j,hlaw hw₁ hw₂ hy₁ hy₂ hend hfast hm⟩

end Batch
end Critical.Shield.Method.Vary
