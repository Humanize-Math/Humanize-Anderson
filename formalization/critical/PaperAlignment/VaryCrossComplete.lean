import PaperAlignment.VaryCrossCalibrate
import PaperAlignment.VaryLaunchGrid
import Critical.GridClosure
import FixedMass.Talenti

/-! No matrix-specific comparison hypothesis remains. Positive score
forces the moving record to survive on every fixed dyadic tail. The
canonical path and the moving one are measured with the same parameters.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance varyCrossCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {φ W u} {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}

theorem TestedEstimates.cross_complete {β : ℝ} {p : Parameters α ρ β} (h : TestedEstimates φ W p)
    (hT : TalentiSharpSobolev4)
    (hx : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν) :
    ∃ (s : Seed.Plan p.readout.s.β) (m : Method s.setup) (B : ℝ),
      CrossRoutes φ W u p.readout s m B x c := by
  obtain ⟨H,hH,hprice⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (p.completeCost φ))).exists
  have hL : (0:ℝ) ≤ 2 := by norm_num
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  have seeds := (seed_range (β := β) φ (Seed.copy W 0) hL).and
    ((seed_range (β := β/2) φ (Seed.copy W 0) hL).and
      (seed_range (β := β/2/2) φ (Seed.copy W 0) hL))
  have hw := end_windows W φ β
  have hstart := MatrixStart.starting (β := β) W φ hx
  have hbox := calibrate_closed W φ u p.tiny hT
  have hfixed := fixed_range φ W p.readout hL (le_refl 63)
  have hexit := exit_range φ W (p.readout.s.β/2/2)
  obtain ⟨b,⟨⟨⟨⟨l,hr⟩,hstart,hbox⟩,hw,hsup⟩,hhalf,⟨hseed,hseed',hseed₂⟩,hb,h₁,h₂,h₃⟩,hf,he⟩ :=
    ((((h.2.and_eventually (hstart.and hbox)).and_eventually (hw.and (Gauge.supplied W φ))).and_eventually
      (hc'.and (seeds.and ((eventually_gt_atTop (0:ℝ)).and
      ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and
      ((Alarm.OffBall.clipping W φ hH).and (Gauge.exists_large (β := p.readout.s.β) W φ))))))).and_eventually
      (hfixed.and hexit)).exists
  obtain ⟨n,⟨G,hs⟩,hc,h₀,h₀',h₀₂,hp,hp₂⟩ :=
    (hr.and_eventually (calibrated_heat φ W p hT hprice hb l)).exists
  obtain ⟨g⟩ := hc.family
  have hh : 103 < (p.heatCandidate φ W b l n).H := by rw [hc.score]; norm_num
  have hr' := hw _ hc.basis hseed g hh hb hc.step hc.gap.le p.tiny hT h₁
  exact ⟨p.heatSeed φ W b,p.heatCandidate φ W b l n,b,
    calibrated_cross hx (hstart _) (hbox _ _ hc.step hc.gap.le g hh)
      hν hpos p.rate p.upper hf he hc hb p.tiny hT h₁ h₂ (h₃ _ _ hc.step) hseed hseed'
      (hsup _ hseed' hc.basis.half) hseed₂ hp₂ h₀ h₀' h₀₂ hhalf
      (hr'.mono fun _ hR => hR.mono fun _ hJ {C} => hJ (C := C) h.1) hp h.1 hs⟩

theorem cross_complete
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν) :
    ∃ (α : ℝ) (d : LocalPlan (α/2)) (s : Seed.Plan d.s.β) (m : Method s.setup) (B : ℝ),
      0 < α ∧ CrossRoutes φ W u d s m B x c := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨α,_,hr⟩ := motion_complete φ W hT
  obtain ⟨_,p,hp⟩ := hr.exists
  obtain ⟨s,m,B,h⟩ := hp.cross_complete hT hw hν hpos
  exact ⟨α,p.readout,s,m,B,p.rate,h⟩

end Critical.Trajectory.Chart
