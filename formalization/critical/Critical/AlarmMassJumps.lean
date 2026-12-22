import Critical.AlarmMassCrossing
import Critical.LocalMaskScale

/-! Second moment of the centered change at one level of the
painted mesh. Before the exit, a union over a fixed set of neighboring
labels suffices for the diagonal part of the estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n κ : ℝ} {s : Setup β}
    {i : Cutoff} {m : Method s} {r : Mesh s N τ}
    {L B c H J : ℝ} {hn : 0 < n} {j : ℕ}
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)

def jumpSize (s : Setup β) (κ : ℝ) :=
  4*s.M*(stateCost (10*s.δ) κ)^2

def jumpFee (s : Setup β) (κ τ H J : ℝ) :=
  regionalCost ((jumpSize s κ)^2*(2*4+1)^4*J)
    (insertionError (10*s.δ) κ (4*s.M) (s.potential/τ) * Real.exp (-(κ/6/16)*H))
      (jumpSize s κ) H (κ/6/16)

theorem jump_geometry {r : Mesh s N (micro L B i)}
    (hl : 0 ≤ L) (hb : 0 < B) (hn' : 1 ≤ n) (hj : j < r.k)
    (hH : 8*m.separation φ L B*n ≤ H) :
    0 < H ∧ 8*m.padding φ i r j ≤ H*crossRadius r j ∧
    16*m.cellRadius r n j ≤ H*crossRadius r j := by
  have hw : 0 < crossRadius r j := Real.sqrt_pos.mpr (r.pos _)
  have hs := m.separation_pos φ L B
  have hn := zero_lt_one.trans_le hn'
  have hu := mul_le_mul_of_nonneg_right hH hw.le
  have hp := m.separation_bound φ i r hl hb hn' j hj
  have hc := m.cellRadius_pos r hn j
  have ht : 0 ≤ m.padding φ i r j :=
    le_trans (mul_nonneg i.positive.le φ.radius_nonneg) (le_max_left _ _)
  refine ⟨lt_of_lt_of_le (by positivity) hH,?_,?_⟩ <;>
    unfold crossRadius at hu ⊢ <;> linarith only [hu,hp,hc,ht]

namespace Crossing
variable (h : Crossing i m r B c hn j hG κ)

def observed (z : Space Ω) :=
  let u := m.data W φ i r j z
  face (h.post u) (h.pre u)

theorem observed_cost (hn' : 1 ≤ n)
    (hH : 0 < H) (hpad : 8*m.padding φ i r j ≤ H*crossRadius r j)
    (hrad : 16*m.cellRadius r n j ≤ H*crossRadius r j)
    (hJ : 0 ≤ J)
    (ha : ∀ l, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j l) ≤ J) :
    ∃ c₀ : ℝ, (∫ z, (h.observed W φ z - c₀)^2 ∂(supply P)) ≤ jumpFee s κ τ H J := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let w := crossRadius r j
  let b := r.tiles j
  let A := m.active W φ i r B c d a hn j
  let Z := m.data W φ i r j
  let F (k : Fin b.n) (u) := impact b k (h.post u) (h.pre u)
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hu : w ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow]; exact r.unit _ h.valid.le⟩
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have ht : 0 < τ := r.start ▸ r.pos 0
  have ha' (k) : MeasurableSet (A k) := CellsData.event_measurable _ _
  have hf (k u) : |F k u| ≤ jumpSize s κ := (h.impact_cell u k).bound
  have hM : 0 ≤ 4*s.M := mul_nonneg (by norm_num) s.nonneg
  have hs : 0 ≤ jumpSize s κ := mul_nonneg hM (sq_nonneg _)
  have hE := insertionError_nonneg hd hM (div_nonneg s.bound ht.le) κ
  have hj : j < r.k := (Nat.lt_succ_self _).trans h.valid
  have hl : Nonempty (LocalCells W φ i m r j b (h.observed W φ)
      ((jumpSize s κ)^2*(2*4+1)^4*J)
      (insertionError (10*s.δ) κ (4*s.M) (s.potential/τ))
      (jumpSize s κ) H (κ/6)) := by
    refine ⟨⟨hj,hw,hu,by positivity,hE,hs,hH,div_pos h.gap (by norm_num),
      hpad,F,(fun z => impact_sum b (h.post (Z z)) (h.pre (Z z)) hw),
      h.measurable,hf,?_,?_⟩⟩
    · intro k
      refine rare_charge b k hw hu (by norm_num : (0:ℝ) < 4) hJ A ha' ha
        (fun z => F k (Z z)) ((h.measurable k).comp (m.data_measurable W φ i r j))
        (fun z => hf k (Z z)) ?_
      intro z hz
      apply Impact.vanish
      intro f h'
      apply sub_eq_zero.mp
      rw [← ContinuousLinearMap.sub_apply,h.jump]
      refine (insertion_cell i m r B c d a hn j k (Z z) f h').2 ?_
      intro k' hk'
      have h₀ : z ∉ m.active W φ i r B c d a hn j k' := hz k' hk'
      rw [m.active_eq] at h₀
      exact h₀
    · intro k R hR u v hv
      have hh : m.cellRadius r n j ≤ R/2 := by linarith only [hR,hrad]
      have h₀ : w ≤ m.cellRadius r n j := by
        rw [cellRadius,add_mul,one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (mul_pos m.dependency_pos hn).le hw.le)
      have h₁ : m.cost r n (j+1) ≤ m.cellRadius r n j :=
        (m.cost_bound r hn j hj).trans (by
          rw [cellRadius,add_mul]
          exact le_add_of_nonneg_right (by positivity))
      have h₂ : m.cost r n j ≤ m.cellRadius r n j := by
        rw [m.cost_step] at h₁
        exact (le_add_of_nonneg_right (hw.le.trans (m.reach_large hn' hw))).trans h₁
      have he (l) (hl : m.cost r n l ≤ m.cellRadius r n j) :=
        agreement i m r B c d a hn j hn' l (x := b.center k) (R := R/2)
          (u := u) (v := v) (fun t z hz => hv t z (Metric.closedBall_subset_closedBall
            (by linarith only [hh,hl] : R/2+m.cost r n l ≤ R) hz))
      refine impact_comparison hw hu hd h.gap b k (h.impact_cell _ _) (h.impact_cell _ _)
        (h.last _) (h.first _) (h.last_bound _) (h.last_bound _)
        (h.first_bound _) (h.first_bound _) (h₀.trans hh) ?_ ?_
      · rw [h.after,h.after]
        exact he _ h₁
      · rw [h.before,h.before]
        exact he _ h₂
  exact hl.some.regions.square

end Crossing
end Critical.Shield.Alarm.Mass
