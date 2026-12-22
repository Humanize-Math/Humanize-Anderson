import Critical.MeterSensorMargin
import Critical.ScoreRange
import Critical.ScoreFaults

/-! A diagonal sequence selected from recurrent counterexamples.
Different retained records can come from different mass windows.
All rates used after selection are shared. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget
variable {L T α : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {D₀ : ℝ} {hb : 0 ≤ D₀} {d : Direct.List} {i : ℕ}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)}
   {r : Contact.Rates} {j : ℕ}


structure Chosen (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B K T : ℝ)
    (e : TailRange) (i : ℕ) (F : ℝ → Probes)
    (b : Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B)) : Prop where
  size : (i:ℝ) ≤ b.p.i.length
  mode : Mark.zeroMode b 0 ≤ K
  indices : ∀ z, (b.site.window z).probes = F (Real.sqrt b.time)
  frequent : Real.exp (-(T*b.p.i.length)) < (supply P).real ((row b).failures (Shield.Frozen.margin m.H))
  start : Initial b
  first : Tiny b
  geometry : (row b).Geometry m.width.B
  estimates : ∀ j ≤ b.j, ∀ x ∈ Icc ((full b).logRadius j) ((full b).logRadius (j+1)),
    SmallPoints (supply P) ((full b).field j x) (Force.eighth x)
      (Real.exp x) b.p.i.length (roughThreshold e.f b.p.i.length 4) (min e.z 1) (i+1) e.c

theorem pick {e' : TailRange}
    (h : ∀ J, PrefixControl W φ q m L B J rates e)
    (hh : ∀ J, PeelControl W φ q m L B J rates e')
    (hB : 0 < B) (pr : m.Profiles) (mv : MovingProbes m)
    (hK : 1 < (β/6)^(1/4:ℝ)*K)
    {F : ℝ → Probes} (hr : Returns W φ m L B J T r F) (i : ℕ) :
    ∃ b, Chosen W φ m L B K T e i F b := by
  choose v hn ha hi using hr
  have hl : Tendsto (length v) atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  have ho n := stretch (ha n).1 rates
  have hf := SelectionBounds.zero_mode (h _) (hh _) hB pr mv hK hl ho
  have hg := geometry (m := m) (W := W) (φ := φ) (L := L) (B := B) (J := J)
  have he := ((h _).capped hl ho (i+1) (by positivity)).and
    ((first_small (h _) hl ho).and ((initial_small hl (fun n => (ho n).1)).and
    ((hl.eventually hg).and (hl.eventually_ge_atTop i))))
  obtain ⟨n,hz,hp,ht,hu,hg',hi'⟩ := (hf.and_eventually he).exists
  exact ⟨v n,hi',hz,hi n,(ha n).2,hu,ht,hg' _ le_rfl (ha n).1.1.wide,hp⟩

namespace Chosen
variable {F : ℕ → ℝ → Probes}
    (h : ∀ i, Chosen W φ m L B K T e i (F i) (v i))
include h

theorem grows : Tendsto (length v) atTop atTop :=
  tendsto_atTop_mono (fun n => (h n).size) tendsto_natCast_atTop_atTop

theorem points : PointEstimates v e.f (min e.z 1) e.c := by
  intro C _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop C] with i hi
  intro j hj x hx z hz y w hyw
  apply (h i).estimates j hj x hx z hz y w
  exact hyw.trans (mul_le_mul_of_nonneg_right
    (hi.trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

theorem faint (hmv : MovingProbes m) : Faint v := by
  intro α ha hα i j hij k
  let C := Real.exp (2*j)
  have he : Tendsto (fun n => C*(tiny (length v n)^496/2)*‖k.asLp‖*‖k.asLp‖) atTop (𝓝 0) := by
    simpa only [zero_pow (show (496:ℕ) ≠ 0 by decide),zero_div,mul_zero,zero_mul,Function.comp_def]
      using (((((tiny_zero.comp (grows h)).pow 496).div_const 2).const_mul C).mul_const
        ‖k.asLp‖).mul_const ‖k.asLp‖
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) he
  exact (shift_mean (v n).allowed hmv ha hα hij k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((h n).first j)
      (Real.exp_pos _).le) (norm_nonneg _)) (norm_nonneg _))

end Chosen
end Critical.Shield.Alarm.Selection
