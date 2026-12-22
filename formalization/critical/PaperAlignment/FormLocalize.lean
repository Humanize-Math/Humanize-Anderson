import PaperAlignment.FormLocal
import PaperAlignment.FormCrowd
import Critical.AlarmIndependent
import Critical.JointOffTapeRead

/-! A finite enlargement for every rough-kernel threshold.
The enlargement uses the actual tape with its noise padding. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Rows
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
open Classical

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {V : Space Ω → UnitTorusOperator}
  {j : ℕ} {w H b U z A t c N : ℝ} {ht : 0 < t}

def score (ht : 0 < t) (w : ℝ) (V : Space Ω → UnitTorusOperator) (o : UnitTorus)
    (ω : Space Ω) := physicalRoughKernelSupremum ht w (V ω) o

omit [MeasurableSpace Ω] in
theorem score_bound (hw : 0 < w)
    (hr : ∀ ω f, unitTorusL2Conjugation (V ω f) = V ω (unitTorusL2Conjugation f))
    (ω : Space Ω) (o : UnitTorus) :
    score ht w V o ω ≤ z ↔ Bound (raw ht (V ω)) w z o := by
  rw [score,physicalRoughKernelSupremum_le_iff ht hw]
  have he (x y : UnitTorus) :
      physicalRoughKernelEnvelope ht w (V ω) x y =
      weight w x y * |raw ht (V ω) (x,y)| := by
    unfold physicalRoughKernelEnvelope weight
    have hh := congrArg norm (physicalHeatSmoothedKernel_real_of_conjugation ht _ (hr ω) x y)
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    exact congrArg (_ * ·) hh.symm
  simp only [he,Bound]

theorem uniform (hw : 0 < w) (hH : 0 ≤ H) (hb : 0 < b)
    (hf : HasTape W φ m p j w H b (raw ht ∘ V))
    (hr : ∀ ω f, unitTorusL2Conjugation (V ω f) = V ω (unitTorusL2Conjugation f))
    (ω : Space Ω) (o : UnitTorus) :
    score ht w V o ω ≤ H*loss b := by
  obtain ⟨F,_,hl,he⟩ := hf
  apply (score_bound hw hr ω o).mpr
  rw [show raw ht (V ω) = F (m.data W φ p.i p.r j ω) from congrFun he ω]
  exact bounded hl hw hH hb _ _

theorem localized (hw : 0 < w) (hw' : w ≤ 1) (hH : 0 ≤ H) (hb : 0 < b) (hu : 1024 ≤ U)
    (hf : HasTape W φ m p j w H b (raw ht ∘ V))
    (hr : ∀ ω f, unitTorusL2Conjugation (V ω f) = V ω (unitTorusL2Conjugation f))
    (hj : j < p.r.k) (ha : 0 ≤ A) (hA : 2*(2*(U*w)+m.padding φ p.i p.r j) ≤ A*w)
    (hz : 2*H*loss (b/2)*Real.exp (-(b/512*U)) ≤ z)
    (hs : ∀ o, (supply P).real {ω | z < score ht w V o ω} ≤ Real.exp (-c*N))
    (a : Seed.Cover w) (s : Finset (Fin a.n)) (k : ℕ) :
    (supply P).real {ω | (k:ℝ)*(2*(A+1)+1)^4 <
      ((s.filter (fun i => 3*z < score ht w V (a.center i) ω)).card:ℝ)} ≤
      (s.card:ℝ)^k * Real.exp (-(c*k)*N) := by
  obtain ⟨F,hF,hl,he⟩ := hf
  let T := m.data W φ p.i p.r j
  have he' (ω) : raw ht (V ω) = F (T ω) := congrFun he ω
  have hR : 0 < U*w := mul_pos (by linarith) hw
  let S (o : UnitTorus) := (completeAt j o (U*w)) ⁻¹' {a | Bound (F a) w (2*z) o}ᶜ
  have hm (o) : MeasurableSet (S o) :=
    (measurable_event hF hw o (2*z)).compl.preimage (completeAt_measurable j o _)
  have hc (o : UnitTorus) (ω) (i) (y) (hy : y ∈ testing (U*w) o) :
      (T ω i y).re = (completeAt j o (U*w) (T ω) i y).re :=
    congrArg (fun f : RegionalNoiseSample (testing (U*w) o) => f ⟨y,hy⟩)
      (congrFun (completeAt_inside j o hR (T ω)).symm i)
  refine tail (a := a) (μ := supply P) (c := c) (N := N) hw hw' ha s
    (fun i => {ω | 3*z < score ht w V (a.center i) ω})
    (fun i => T ⁻¹' S (a.center i)) ?_ ?_ k ?_
  · intro i ω hω
    change 3*z < score ht w V (a.center i) ω at hω
    change ¬ Bound (F (completeAt j (a.center i) (U*w) (T ω))) w (2*z) (a.center i)
    intro hne
    apply not_le_of_gt hω
    apply (score_bound hw hr ω (a.center i)).mpr
    rw [he']
    exact transfer (z := 2*z) hl hw hH hb hu (hc _ ω) (by linarith only [hz]) hne
  · intro i
    refine le_trans (measureReal_mono ?_) (hs (a.center i))
    intro ω hω
    change z < score ht w V (a.center i) ω
    apply lt_of_not_ge
    intro hne
    change ¬ Bound (F (completeAt j (a.center i) (U*w) (T ω))) w (2*z) (a.center i) at hω
    apply hω
    have hh := (score_bound (ht := ht) hw hr ω (a.center i)).mp hne
    rw [he'] at hh
    exact transfer (z := z) hl hw hH hb hu (fun i' y hy => (hc _ ω i' y hy).symm)
      (by linarith only [hz]) hh
  intro f hd
  refine separated_events W φ p.i m p.r j hj (fun i => a.center (f i)) (R := 2*(U*w))
    (fun _ _ h => hA.trans_lt (hd h)) (fun i => S (a.center (f i))) (fun _ => hm _) ?_
  intro i u v huv
  simp only [S,Set.mem_preimage,completeAt_local j _ hR u v huv]

end Critical.Shield.Alarm.OffBall.Source.Rows