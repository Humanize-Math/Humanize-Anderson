import PaperAlignment.FormLocalize
import PaperAlignment.FormSeries
import Critical.AlarmEndTape
import Critical.ContactSurveyStamp

/-! The screened kernel in the actual cells of the physical mesh,
at the observation and every earlier pre-correction stamp. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical Scan Mass Mass.Force

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {L B σ : ℝ}

variable (v : Visit (supply P) scope) (d : ℕ)

abbrev width := Real.sqrt (v.stamp d)
abbrev grid : Seed.Cover (width v d) := v.p.r.tiles (v.j-d)

theorem width_pos : 0 < width v d := Real.sqrt_pos.mpr (v.stamp_pos d)
theorem width_le : width v d ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one,(v.p.r.unit _ ((Nat.sub_le v.j d).trans_lt
    v.inside)).trans_eq (one_pow _).symm⟩
theorem width_eq : Real.exp (Scan.top v d) = width v d :=
  Real.exp_log (width_pos v d)

def cells (u : ℕ) :=
  Finset.univ.filter (fun i => v.site.z ∈ Metric.ball ((grid v d).center i)
    (Real.exp u * width v d))

def peak (hσ : 0 < σ) (i : Fin (grid v d).n) (ω : Space Ω) :=
  score (mul_pos hσ (sq_pos_of_pos (width_pos v d))) (width v d) (v.effAt d)
    ((grid v d).center i) ω

theorem peak_nonneg (hσ : 0 < σ) (i : Fin (grid v d).n) (ω : Space Ω) :
    0 ≤ peak v d hσ i ω :=
  physicalRoughKernelSupremum_nonneg _ (width_pos v d) _ _

theorem cells_count (u : ℕ) : ((cells v d u).card:ℝ) ≤ 3^4*(Real.exp u)^4 := by
  have he := (grid v d).overlap (width_pos v d) (width_le v d)
    (Real.exp_pos (u:ℝ)) v.site.z
  simp only [Set.indicator,Finset.sum_boole] at he
  rw [← mul_pow]
  exact he.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) u)]) 4)

theorem rating (ho : v.p.Origin W φ L B) :
    2*m.padding φ v.p.i v.p.r (v.j-d) ≤
      4*m.separation φ L B * width v d := by
  have hj : v.j-d < v.p.r.k := (Nat.sub_le _ _).trans_lt v.inside
  have h : v.p.r.t (v.j-d) ≤ (Real.exp (Scan.top v d))^2 := by
    rw [width_eq,width,Real.sq_sqrt (v.stamp_pos d).le]
    exact (v.p.r.step _ hj).1
  have he := pad_tape ho hj h
  rw [width_eq] at he
  linarith only [he]

theorem field_real_at (ho : v.p.Origin W φ L B) (ω : Space Ω) (f : UnitTorusL2) :
    unitTorusL2Conjugation (v.effAt d ω f) = v.effAt d ω (unitTorusL2Conjugation f) := by
  rw [← top_field ho.regular d]
  have hj : v.j-d ≤ (full v).k := Nat.sub_le _ _
  exact Scan.field_real (full v) ho hj (right_mem_Icc.mpr ((full v).ordered _ hj)) ω f

theorem snapshots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles)
    (L B : ℝ) (hσ : 0 < σ) (hσ' : σ ≤ 1/16) :
    ∃ H b N : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      (v : Visit (supply P) s), v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ d : ℕ,
      HasTape W φ m v.p (v.j-d) (width v d) H b
        (raw (mul_pos hσ (sq_pos_of_pos (width_pos v d))) ∘ v.effAt d) := by
  obtain ⟨H,b,N,hH,hb,hh⟩ := Scan.tape_sources (L := L) (B := B) W φ m h hσ σ
  refine ⟨H,b,N,hH,hb,?_⟩
  intro s v ho hn d
  have hj : v.j-d ≤ (full v).k := Nat.sub_le _ _
  have hx : Scan.top v d ∈ Icc ((full v).logRadius (v.j-d)) ((full v).logRadius (v.j-d+1)) :=
    right_mem_Icc.mpr ((full v).ordered _ hj)
  have ht := mul_pos hσ (sq_pos_of_pos (width_pos v d))
  have hs : σ*(Real.exp (Scan.top v d))^2 = σ*(width v d)^2 := by rw [width_eq]
  have hc : 4*(σ*(width v d)^2) ≤ 1 := by
    have hu := pow_le_one₀ (width_pos v d).le (width_le v d) (n := 2)
    linarith only [mul_le_of_le_one_right hσ.le hu,hσ']
  have he := hh ho hn (full v) _ hj _ hx ht hs.le hs.ge hc
  rw [top_field ho.regular,width_eq] at he
  exact he

end Critical.Shield.Alarm.OffBall.Source.Rows