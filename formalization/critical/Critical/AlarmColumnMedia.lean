import Critical.AlarmColumnRead
import Critical.AlarmColumnDistortion

/-! A snapshot on either side of an insertion. Translation covariance
comes from the actual replayed probes. The size of an exterior change
is paid for by the Green transfer rather than an entrywise comparison
of unbounded operators. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance columnMediaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n w δ κ C γ α D K E J : ℝ} {s : Setup β}
    {i : Cutoff} {m : Method s} {r : Mesh s N τ}
    {L B c H : ℝ} {hn : 0 < n} {j : ℕ}
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)

def Traces (w C γ : ℝ) (hw : 0 < w) (hG : matrixCube G (1/8)) : Prop :=
  ∀ x, Located (sampleDual hw hG x) x w C γ

theorem medium_column (hm : MovingProbes m) (hj : j < r.k) (hn' : 1 ≤ n)
    (l : ℕ) {V : Space Ω → UnitTorusOperator} (h : Observable V)
    (p : Tape j → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (hp : ∀ u, (p u).U =
      (m.startAt i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j l).V u)
    (hv : ∀ z, V z = (p (m.data W φ i r j z)).effective)
    (ht : ∀ u, (p u).Transfer w κ) (b : Cover w)
    (hw : 0 < w) (hs : 0 < δ) (hk : 0 < κ) (hd : 0 < D)
    {x : ℝ} (he : Real.exp x = w)
    (hh : Traces w C γ hw hG)
    (ha : w + m.padding φ i r j ≤ D*w/12)
    (ha' : m.cost r n l ≤ D*w/8)
    (hK : 2*sampleSize C γ δ κ ≤ K)
    (hJ : 0 ≤ J)
    (hΔ : ∀ u v a, ‖slice b a (((p v).U-(p u).U) ((p v).state unitVector))‖ ≤ J)
    (hE : ∀ R : ℝ, D/4 ≤ R → sampleError C γ δ κ J * Real.exp (-(sampleRate γ κ)*(R/2)) ≤
      E * Real.exp (-(4*α*R))) :
    ColumnMix (supply P) (evaluation (supply P) V x) (K/w^2) (E/w^2) D α w ∧
      ∀ y, (∫ z, evaluation (supply P) V x z y ∂(supply P)) = 0 := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  have hc := (hh 0).bound
  have hK' := sampleSize_pos hc hs γ κ
  have hK'' : 0 ≤ K := by linarith only [hK,hK']
  have hu := snapshot_measurable (m.startAt i r B c d a hn j l) p (m.base_ref i r B c d a hn j l) hp
  refine read_column W φ i m r j h (fun u => (p u).effective) hu hv ?_ x hj hw hd ha
    (by positivity) ?_ ?_
  · intro y u f
    refine Medium.shift (p := p u) (q := p (move y u)) (transport_matrix hG y) ?_ f
    intro g
    rw [hp,hp]
    exact (hm.replay r a hn j i B c d y u (transport_matrix hG y) l).1 g
  · intro y u
    rw [raw_at hw he]
    refine (sample_size hw hs hk (ht u) b (hh y)).trans ?_
    rw [div_right_comm K]
    exact div_le_div_of_nonneg_right (by linarith only [hK]) (sq_nonneg _)
  · intro y R hR u v hv
    have hl := agreement i m r B c d a hn j hn' l (x := y) (R := R/2)
      (u := u) (v := v) (fun t z hz => hv t z (Metric.closedBall_subset_closedBall
        (by linarith only [hR,ha'] : R/2+m.cost r n l ≤ R) hz))
    rw [raw_at hw he,raw_at hw he]
    refine (sample_gap hw hs hk (ht u) (ht v) b (hh y) hJ (hΔ u v)
      (R := R/2) (by rw [hp,hp]; exact hl)).trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div E,div_right_comm R]
    exact div_le_div_of_nonneg_right (hE _ ((le_div_iff₀ hw).mpr
      (by linarith only [hR]))) (sq_nonneg _)

theorem medium_first {V U : Space Ω → UnitTorusOperator} (h : Observable V) (g : Observable U)
    (p q : Space Ω → Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ)
    (hp : ∀ z, V z = (p z).effective) (hq : ∀ z, U z = (q z).effective)
    (hw : 0 < w) {x : ℝ} (he : Real.exp x = w)
    (hz : ∀ y, (∫ z, evaluation (supply P) V x z y ∂(supply P)) = 0)
    (hy : ∀ y, (∫ z, evaluation (supply P) U x z y ∂(supply P)) = 0)
    (hc : ∀ y, (∫ z, ‖unitHeat (show 0 < w^2/8 by positivity) ((p z).effective unitVector) y -
      unitHeat (show 0 < w^2/8 by positivity) ((q z).effective unitVector) y‖ ∂(supply P)) ≤ J) :
    ∀ y, (∫ z, ‖evaluation (supply P) V x z y-evaluation (supply P) U x z y‖ ∂(supply P)) ≤ 2*J := by
  intro y
  refine (centered_first h g x y (hz y) (hy y)).trans ?_
  simp_rw [hp,hq,raw_at hw he]
  exact mul_le_mul_of_nonneg_left (hc y) zero_le_two

end Critical.Shield.Alarm.Mass
