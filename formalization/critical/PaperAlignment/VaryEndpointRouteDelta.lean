import PaperAlignment.VaryEndpointRoutePair
import PaperAlignment.VaryCrossTwinEnds

/-! Quantitative combination of the two readings, including the last non-dyadic interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteDeltaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Trajectory.Body.Link Batch

def DuoDelta (v : Chart) (j : ℕ) (X Y : ℝ) : Prop :=
  |X-Y| ≤ 4 * scale j ^ (-v.η) * |Y| + 4 * Real.exp (-v.massRate*scale j)

variable {X Y Z : ℝ}

theorem DuoDelta.weaken (h : DuoDelta v j X Y) :
    |X-Y| ≤ 8 * scale j ^ (-v.η) * |Y| + 8 * Real.exp (-v.massRate*scale j) := by
  have hn := scale_pos j
  unfold DuoDelta at h
  linarith only [h,show 0 ≤ scale j ^ (-v.η) * |Y| by positivity,
    Real.exp_pos (-v.massRate*scale j)]

theorem DuoDelta.cap (h : DuoDelta v j X Y)
    (hη : 0 < v.η) (hσ : 0 < v.massRate) (ha : scale j ^ (-v.η) ≤ 1/2)
    (he : |Y-Z| ≤ scale (j+1)^(-v.η)*|Z| + Real.exp (-v.massRate*scale (j+1))) :
    |X-Z| ≤ 8 * scale j ^ (-v.η) * |Z| + 8 * Real.exp (-v.massRate*scale j) := by
  have hn := scale_pos j
  have hd := scale_mono (Nat.le_succ j)
  have he' : |Y-Z| ≤ scale j^(-v.η)*|Z| + Real.exp (-v.massRate*scale j) :=
    he.trans (add_le_add
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hn hd (neg_nonpos.mpr hη.le)) (abs_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hσ.le))))
  have hy : |Y| ≤ |Z| + |Y-Z| := by linarith only [abs_sub_abs_le_abs_sub Y Z]
  have hl := mul_le_mul_of_nonneg_left hy (show 0 ≤ scale j^(-v.η) by positivity)
  have hu := mul_le_mul_of_nonneg_right ha (abs_nonneg (Y-Z))
  unfold DuoDelta at h
  linarith only [h,he',hl,hu,abs_sub_le X Y Z,Real.exp_pos (-v.massRate*scale j),
    show 0 ≤ scale j ^ (-v.η) * |Z| by positivity]

variable {κ : ℝ}

theorem duo_delta
    (hη : 0 < v.η) (hσ : 0 < v.massRate)
    (hs : ∀ᶠ j in atTop, v.EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hd : ∀ᶠ j in atTop, ∀ {w y : Record.Box},
      v.ShortClock (v.point (j+1) w) → v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) w) j →
      v.ShortClock (v.point (j+1) y) → v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) y) j →
      Ends (d.s.β/2) (8*r.accumulated) (j+1) w y → FastClose κ (j+1) w y →
      ∃ x, v.JointChoice φ W d B s m J (4*(2*b.B)) j w y x) :
    ∀ᶠ j in atTop, scale j ^ (-v.η) ≤ 1/2 ∧
      ∀ {w y w' y' : Record.Box},
        PairedRead v φ W d m B b.B j w y → PairedRead v φ W d m B b.B j w' y' →
        Ends (d.s.β/2) (8*r.accumulated) (j+1) y y' → FastClose κ (j+1) y y' →
        DuoDelta v j (w'.reading (v.M j) - w.reading (v.M j))
          (y'.reading (v.M (j+1)) - y.reading (v.M (j+1))) := by
  have ha := (tendsto_rpow_neg_atTop hη).comp scale_tendsto
  have he := scale_exp_tendsto (show 0 < 8*(2*v.massRate) by positivity)
  filter_upwards [hs,hd,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    ha.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    he.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    reading_budget s.beta (show (7:ℝ) ≤ 7 from le_rfl) hσ] with j hs hd hn ha he hb
  refine ⟨ha,?_⟩
  intro w y w' y' hw hw' hend hf
  exact pair_increment hs hn ha he hb hw hw' (hd hw.1 hw.2.1 hw'.1 hw'.2.1 hend hf)

end Critical.Shield.Method.Vary.MatrixStart
