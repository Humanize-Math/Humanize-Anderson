import PaperAlignment.VaryEndpointRoutePair
import PaperAlignment.VaryEndpointRoutePeak
import PaperAlignment.VaryOriginData

/-! Extraction of a positive detector and active input at the actual entry mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteDataFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}


variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {t : Batch.Transit} {rates : Contact.Rates} {e : TailRange}


theorem duo_detector [StandardBorelSpace Ω] [Nonempty Ω]
    (hT : TalentiSharpSobolev4)
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (o : DuoData φ W u d s m B b J A r t rates e) :
    ∃ (w : PAM4D.Grid 4 → ℂ) (ε : ℝ), FourierForm.Bounded w ∧ 0 < ε ∧
      Walk.ActiveTest W φ m B rates w (ε/2) ∧
      ∀ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w := by
  obtain ⟨g⟩ := o.family
  obtain ⟨w,ε,hw₁,hw₂,hε,htest⟩ := VaryEndpoint.meter_probe hν hpos
  have hb := o.fixed.positive
  obtain ⟨K,hK,_,hm',hk⟩ := extended_budget s.beta o.beta
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := o.gap
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨_,hta,hm₁⟩ := o.quarter (Outer.threshold φ + 1)
  obtain ⟨_,_,ht'⟩ := hta.survey (by norm_num) hb g.half.half o.height hK hk' (hm₁ K hm')
  have hd' : d.s.β/2/2 ≤ 10*s.half.half.δ := by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [s.beta,o.step]
  have hactive := meter_active hb hd' o.ready.half.half o.exit ht' hT hw₁ hw₂ (half_pos hε)
  exact ⟨w,ε,hw₁,hε,hactive,htest⟩

theorem duo_active (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hε : 0 < ε) (ha : Walk.ActiveTest W φ m B rates w (ε/2))
    (htest : ∀ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w) :
    ∀ᶠ n in atTop, c n ∈ points (b.ends (x n).i) →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
      (record (x n).i.length_pos ((x n).body (c n))) := by
  have ht := ((VaryEndpoint.Window.clock_ratio hw).sub_const 1).abs
  rw [sub_self,abs_zero] at ht
  filter_upwards [hw.length.eventually ha,htest,hw.width b,hw.root_box,ht.eventually
    (ge_mem_nhds (show 0 < 2*(d.s.β/2/2)/1000 by have := s.beta; positivity))]
    with n ha ht hmass hcube hclock
  intro hc
  let f := x n
  have hi := f.inside (hmass _ hc)
  obtain ⟨_,_,hG⟩ := values f.i.length_pos _ hi
  refine (ha _ ?_ ?_ ?_).2
  · rw [f.cut hi,hG,f.body_matrix]
    exact hclock
  · rw [f.cut hi,hG,f.body_matrix]
    exact hcube
  rw [copied_law,f.record_law φ W hi]
  exact (half_le_self hε.le).trans ht

end Critical.Shield.Method.Vary.MatrixStart
