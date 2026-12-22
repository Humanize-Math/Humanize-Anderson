import PaperAlignment.FixedGuard
import Critical.TransitTestedPulse

/-! A common neighbourhood in the state variable for every prescribed matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance  : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000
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
open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

open Gauge

theorem SweepTest.reference {G : Trajectory.DirectionTest} {K₀ K₁ K₂ : ℝ}
    (h : SweepTest G W φ m B J R C K₀ K₁ K₂)
    (hB : 0 < B) (hJ : 0 < J) (hR : 0 < R) (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2))
    (htrip : PaddedTriple W φ m B J R)
    (hgauge : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (halarm : ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, s.SiteAlarms J R) :
    SweepTest (guardReference W φ m B J R G) W φ m B J R C K₀ K₁ K₂ := by
  intro c
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    ((Board.filtered_ready C c hJ hR htrip).and
    ((Board.cells_eventually W φ m B C hgauge).and ((Board.reference_control W φ m hc).and halarm)))
  filter_upwards [h c,large_tests W φ m B hu,eventually_ge_atTop A₀,eventually_ge_atTop (12000:ℝ),
    eventually_ge_atTop (2*crudePrice m)] with N hG hlarge ha₀ hn hprice
  intro n A θ M w s hs hf ha hp hbase hg hgn hr hθ d hU ht k hk X hx v hv hkin hlo hhi hch hd
  have hN := d.fit.low
  obtain ⟨hfilter,hcell,hcost,hsite⟩ := h₀ A (ha₀.trans hN)
  have hc' := hfilter s
  have he := hd.filtered hr hc'.middle ht hp.1 hgn hU hx hv hlo hhi
  obtain ⟨h₁,h₂,h₃⟩ := he.assign hJ hf hp hc' hU hx hv hlo hhi hch
  have hcell' : d.CellRuns hk X J R n := ⟨h₁,h₂,h₃⟩
  have hm : A ≤ 2*N :=
    hp.1.trans (hs.2.limit (f:=fun u => -u.1) (g:=fun _ => 2*N)
      (by fun_prop) continuousAt_const (fun h => h.top.trans h.short))
  have b := hlarge A ⟨hN,by linarith only [hm,hn]⟩ s
  let p := s.site_shot hB hu hN hm
  let hw := d.room.self_of_nhds
  obtain ⟨hreg,hactive⟩ := hcost d hr hk hch hx hv hlo hhi (hcell s) hcell'
    (by linarith only [hn]) hbase hs hf ha (hsite s) b p hw hkin
  have hnear := p.ref_uniform hw b hn hN (hprice.trans hN) d.room hv hreg hactive
  have hprev := hG hs hf ha hp hbase hg hgn hr hθ d hU ht k hk X hx hv hkin hlo hhi hch hd
  filter_upwards [hprev,hnear.filter_mono nhdsWithin_le_nhds] with u hu' ht'
  refine ⟨hu',?_⟩
  intro _ L M' Y g hf' hM _ _ _ hw' p' h' b' hs'
  have hAM : A ≤ M' := by
    rw [ha,← hf']
    exact max_le hM (Nat.floor_le g.pos.le)
  exact ⟨hv.trans (Real.exp_le_exp.mpr (by linarith only [hAM])),
    fun x₀ h₀ hx₀ => ht' x₀ h₀ hAM (hf.trans hf'.symm) b' hw' p' h' hs' hx₀⟩

end Critical.Shield.Method.Vary
