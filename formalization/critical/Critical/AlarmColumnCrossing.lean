import Critical.AlarmColumnMedia
import Critical.AlarmColumnAverage

/-! A true insertion yields the two- and three-point jump input. We
compare the two sides at one radius on the identical noise tape and
only use the marginal activation probability on each cell. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance columnCrossingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N τ n w δ κ C γ α D K E J : ℝ} {s : Setup β}
    {i : Cutoff} {m : Method s} {r : Mesh s N τ}
    {L B c H : ℝ} {hn : 0 < n} {j : ℕ}
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier)



def possibleDose (δ H : ℝ) := (H+H)*(1+H/δ)

theorem possibleDose_pos (hd : 0 < δ) (hH : 0 ≤ H) : 0 ≤ possibleDose δ H := by
  unfold possibleDose
  positivity

theorem global_dose (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    {a : RealAxis.HeatSymbol} {d : Kinetic} {p q : Medium a d (w^2) δ}
    (b : Cover w) (k : Fin b.n) (hp : ‖p.U‖ ≤ H) (hq : ‖q.U‖ ≤ H) :
    ‖slice b k ((q.U-p.U) (q.state unitVector))‖ ≤ possibleDose δ H := by
  have hh := (norm_nonneg _).trans hp
  exact (slice_norm b k _).trans (((q.U-p.U).le_opNorm _).trans
    (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hq hp)) (state_size hu hw hd hq)
      (norm_nonneg _) (by positivity)))

namespace Crossing

variable (h : Crossing i m r B c hn j hG κ)
local notation "ρ" => crossRadius r j
local notation "σ" => 10*s.δ

include h in
theorem reading {V U : Space Ω → UnitTorusOperator} (hV : Observable V) (hU : Observable U)
    (hv : ∀ z, V z = (h.post (m.data W φ i r j z)).effective)
    (hu : ∀ z, U z = (h.pre (m.data W φ i r j z)).effective)
    (hw : 0 < ρ) (hh : Traces ρ C γ hw hG)
    {x : ℝ} (he : Real.exp x = ρ)
    (hz : ∀ y, (∫ z, evaluation (supply P) V x z y ∂(supply P)) = 0)
    (hy : ∀ y, (∫ z, evaluation (supply P) U x z y ∂(supply P)) = 0)
    (hJ : 0 ≤ J)
    (ha : ∀ l, (supply P).real (m.active W φ i r B c (matrixKinetic G hG)
      (matrixHeat G hG) hn j l) ≤ J) :
    ∀ y, (∫ z, ‖evaluation (supply P) V x z y-evaluation (supply P) U x z y‖ ∂(supply P)) ≤
      2*(sampleCharge C γ σ κ (4*s.M)*J/ρ^2) := by
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let A := m.active W φ i r B c d a hn j
  let Z := m.data W φ i r j
  have hm (k) : MeasurableSet (A k) := CellsData.event_measurable _ _
  have hd : 0 < σ := mul_pos (by norm_num) s.pos
  refine medium_first hV hU (fun z => h.post (Z z)) (fun z => h.pre (Z z))
    hv hu hw he hz hy ?_
  intro y
  refine sample_rare hw hd h.gap (r.tiles j) _ _ (fun z => h.last (Z z))
    (fun z => h.first (Z z)) (hh y) (mul_nonneg (by norm_num) s.nonneg) hJ
    A hm ha (fun z => h.increment (Z z)) ?_
  intro z k u hf
  rw [h.jump]
  have hl := insertion_cell i m r B c d a hn j k (Z z) u hf
  refine ⟨hl.1,fun ht => hl.2 ?_⟩
  intro l hl'
  have h₀ : z ∉ m.active W φ i r B c d a hn j l := ht l hl'
  rw [m.active_eq] at h₀
  exact h₀

include h in
theorem step (hm : MovingProbes m) (hn' : 1 ≤ n)
    {V U : Space Ω → UnitTorusOperator} (hV : Observable V) (hU : Observable U)
    (hv : ∀ z, V z = (h.post (m.data W φ i r j z)).effective)
    (hu : ∀ z, U z = (h.pre (m.data W φ i r j z)).effective)
    (hw : 0 < ρ) (hh : Traces ρ C γ hw hG)
    {x : ℝ} (he : Real.exp x = ρ)
    (hJ : 0 ≤ J) (ha : ∀ l, (supply P).real (m.active W φ i r B c
      (matrixKinetic G hG) (matrixHeat G hG) hn j l) ≤ J)
    (hd : 0 < D) (hpad : ρ + m.padding φ i r j ≤ D*ρ/12)
    (hrad : m.cellRadius r n j ≤ D*ρ/8)
    (hK : 2*sampleSize C γ σ κ ≤ K)
    (hK' : 2*sampleCharge C γ σ κ (4*s.M) ≤ K)
    (hE : ∀ R : ℝ, D/4 ≤ R → sampleError C γ σ κ (possibleDose σ (s.potential/τ)) *
      Real.exp (-(sampleRate γ κ)*(R/2)) ≤ E * Real.exp (-(4*α*R))) :
    ColumnStep (supply P) V U x K E D α (K*J) := by
  have hj : j < r.k := (Nat.lt_succ_self _).trans h.valid
  have h₁ : m.cost r n (j+1) ≤ m.cellRadius r n j :=
    (m.cost_bound r hn j hj).trans (by
      rw [cellRadius,add_mul]
      exact le_add_of_nonneg_right (by positivity))
  have h₂ : m.cost r n j ≤ m.cellRadius r n j := by
    have hh := h₁
    rw [m.cost_step] at hh
    exact (le_add_of_nonneg_right (hw.le.trans (m.reach_large hn' hw))).trans hh
  have hδ : 0 < σ := mul_pos (by norm_num) s.pos
  have ht : 0 < τ := r.start ▸ r.pos 0
  have h₃ := possibleDose_pos hδ (div_nonneg s.bound ht.le)
  obtain ⟨hb,hy⟩ := medium_column W φ hm hj hn' j hU h.pre h.before hu
    h.first (r.tiles j) hw hδ h.gap hd he hh hpad (h₂.trans hrad) hK h₃
    (fun u v k => global_dose hw (hh 0).unit hδ _ k (h.first_bound u) (h.first_bound v)) hE
  obtain ⟨hf,hz⟩ := medium_column W φ hm hj hn' (j+1) hV h.post h.after hv
    h.last (r.tiles j) hw hδ h.gap hd he hh hpad (h₁.trans hrad) hK h₃
    (fun u v k => global_dose hw (hh 0).unit hδ _ k (h.last_bound u) (h.last_bound v)) hE
  constructor
  · rw [he]; exact hb
  · rw [he]; exact hf
  intro y
  refine (h.reading W φ hV hU hv hu hw hh he hz hy hJ ha y).trans ?_
  rw [he,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hJ) (sq_nonneg _)

end Crossing
end Critical.Shield.Alarm.Mass
