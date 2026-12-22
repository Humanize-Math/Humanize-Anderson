import Critical.OriginFieldOpen
import Critical.ScoreExclusion
import Critical.OriginFieldSample

/-! Initial small-radius activation. Up to the observed face the
tape at fixed mesh and the physical tape have identical potential,
reference symbol, clipping scale and time increments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.Selection

namespace Room

private def exactTrust (m : Method q.setup) (P : ProbabilityMeasure Ω) (ρ : Cutoff)
    (x τ : ℝ) (a : RealAxis.HeatSymbol) (b : Sample (Space Ω)) {t : ℝ} (ht : 0 < t) :=
  let w := Real.sqrt t
  let tile := (Seed.cover (Real.sqrt_pos.mpr ht)).some
  ∀ u : Fin tile.n, (law P : Measure (Space Ω)).real
    {ω | ∃ y, dist y (tile.center u) ≤ 2*w ∧
      (m.H-2 ≤ (m.probes w).run b a t (m.C*⌊ρ.length⌋₊*w) ω y ∨
        Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*q.setup.δ))}
    ≤ Seed.deviation ρ x τ t


private theorem trust_at {a b : Course (Space Ω) m}
    (hs : Sync a b) (hx : a.x = b.x) {j : ℕ}
    (ht : ∀ l ≤ j+1, a.r.t l = b.r.t l)
    (hu : b.trusted (supply P) j) : a.trusted (supply P) j := by
  change exactTrust m P a.i a.x a.τ a.a (a.pre j) (a.r.pos (j+1))
  have he := hs.phase j (fun l hl => ht l (hl.trans (Nat.le_succ j)))
  have hb (τ t : ℝ) (hp : 0 < t) (he : τ = b.τ) (ht : t = b.r.t (j+1)) :
      exactTrust m P b.i b.x τ b.a (b.pre j) hp := by
    subst τ t
    exact hu
  rw [hs.input,hx,hs.symbol,he]
  exact hb _ _ _ hs.start (ht _ le_rfl)

end Room

def ActiveCore (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → ∀ {w : Input} (h : s.Room w)
    (v : Gauge W φ m B (-w.1)), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    Trajectory.Body.Safe β (2*J) (-w.1) w.2.1 → ∀ {y : ℝ}, s.Shot y → y ≤ -β*(-w.1) →
    Through (v.sample w.2.1) P y R → h.Activation (s.grid.firstFace y) (Real.exp (-β*A))

theorem active_cores (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ActiveCore W φ m B J R N := by
  obtain ⟨l,hr⟩ := (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT).exists
  filter_upwards [hr] with R hr
  have hm := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hm.eventually hr] with J hr
  obtain ⟨U,hU⟩ := eventually_atTop.mp hr
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (20*V/β)]
    with N hN h₁ h₂
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  have hu := hU _ hn'
  have hw := hu a ha (v.valid hs)
  have heq : s.startTime = a.τ := (h.sync_course (v := v) hm hf).start
  have hy' : y ≤ a.r.logPoint a.r.k := by rw [final_radius]; exact hy
  obtain ⟨hk,ht⟩ := s.grid.first_match a.r heq
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
    (p.arc.2.trans (s.grid.log_terminal _)) hy'
  have h₀ : a.r.logPoint 0 ≤ y := (s.start_order v hm).trans
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
  have hx : Face a y (s.grid.firstFace y) := by
    rw [hk]
    exact ⟨(a.r.first_spec h₀ hy').1,(a.r.first_spec h₀ hy').2⟩
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap

  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp (h₂.trans hn)
  have he : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le.trans_eq (by rw [hf])
  refine h.earlier_safe (J := J) ⟨hm,he,hs⟩ (h₁.trans hn) hv hf p.bound ?_
  intro j hj
  exact Room.trust_at (h.sync_course (v := v) hm hf) rfl
    (fun t h => ht t (h.trans hj)) (hpr _ hj)

end Gauge
end Critical.Shield.Method.Vary
