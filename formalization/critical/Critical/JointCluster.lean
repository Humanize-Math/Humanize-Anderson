import Critical.JointScore

/-! Two complete histories, on the same initial sample and auxiliary
fields. The good event concerns support of active cells, saturation
of the Rayleigh fallback, and sparse mass of local probe solutions.
It contains no bounds on derivatives or variations of masks. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B c v S D Y M E U : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i))
  (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

def masksAt (c : ℝ) (z : Space Ω) (k : ℕ) :=
  m.decisionAt W φ i r B d a hn c k z

def Cluster (c v S D : ℝ) (K : ℕ) (z : Space Ω) : Prop :=
  let F := m.masksAt W φ i r d a hn v z
  let G := m.masksAt W φ i r d a hn c z
  let Q := fun w k => (m.live W φ i r B w d a hn k).start
  (∀ x, ¬ Ladder.chain (m.edge r n D F G) (K+1) x) ∧
    ∀ k < r.k, ∀ w, w = c ∨ w = v →
      m.clean i r (n := n) a k (Q w k) z ∧
      m.sparseProbes i r hn (sensorRef s a) F G D (Ladder.leakage S K) k ((Q w k).A z)

theorem accumulated_eq (c v : ℝ) (k : ℕ) (z : Space Ω) :
    let F := m.masksAt W φ i r d a hn v z
    let G := m.masksAt W φ i r d a hn c z
    let Q := fun w => (m.live W φ i r B w d a hn k).start
    (Q v).A z = Local.shift ((Q c).A z) (accumulated i r hn F G (v-c) k) := by
  intro F G Q
  have hr (w : ℝ) : (Q w).ref = d :=
    (m.rule W r a n).principal r hn (original W φ i B w d) k
  have he : (Q v).V z - (Q c).V z = accumulated i r hn F G (v-c) k := by
    unfold Q
    rw [m.live_sum,m.live_sum,add_sub_add_comm,original_shift,← Finset.sum_sub_distrib,
      accumulated]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [m.insert_eq,m.insert_eq]
    rfl
  ext u : 1
  rw [Local.shift_apply,Sample.apply,Sample.apply,hr,hr,← he,ContinuousLinearMap.sub_apply]
  abel

theorem mask_eq (c : ℝ) (z : Space Ω) (k : ℕ) :
    m.masksAt W φ i r d a hn c z k =
      (m.test r a n k (m.live W φ i r B c d a hn k).start).mask m.d
        (Real.sqrt_pos.mpr (r.pos (k+1))) (m.input W r n k) z := by
  rw [masksAt,decisionAt,Rule.equation]
  rfl

theorem cluster_score_cost (hu : 0 ≤ U) : 0 ≤ m.markCost U := by
  have h := m.pos
  unfold markCost
  positivity

theorem step_price (hu : 0 ≤ U) (hS : m.markCost U*(1+r.k*s.M) ≤ S^2)
    {k : ℕ} (hk : k < r.k) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E) (b : ℝ) :
    m.markCost U*(|b| + k*s.M*(Y+E*M)) ≤ S^2*(|b| + Y + E*M) := by
  have hm := s.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ |b| + Y + E*M))
  rw [mul_assoc (m.markCost U)]
  apply mul_le_mul_of_nonneg_left _ (m.cluster_score_cost hu)
  have hk' : (k : ℝ) ≤ r.k := Nat.cast_le.mpr hk.le
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hm)
    (by positivity : 0 ≤ Y+E*M)
  linarith only [hp,mul_nonneg (by positivity : 0 ≤ (r.k:ℝ)*s.M)
    (abs_nonneg b),hY,mul_nonneg hE hM]

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem cluster_bound (hl : 0 ≤ L) (hb : 0 < B) (fit : Fits s N n m.width.B)
    (hg : d.D = (matrixKinetic G hG).D) (hp : Principal d) (good : s.Good N n)
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    {K : ℕ} (hs : 2 ≤ S) (hS : m.markCost switch_exists.choose*(1+r.k*s.M) ≤ S^2)
    {z : Space Ω} (h : m.Cluster W φ i r d (matrixHeat G hG) hn c v S D K z)
    (k : ℕ) (hk : k < r.k) (x : UnitTorus) :
    let H := m.masksAt W φ i r d (matrixHeat G hG) hn
    |H v z k x - H c z k x| ≤ r.t (k+1)*S^(Ladder.price K)*|v-c| := by
  intro H
  let a := matrixHeat G hG
  let F := H v z
  let G' := H c z
  let Q := fun w l => (m.live W φ i r B w d a hn l).start
  have hU := switch_exists.choose_spec
  have hE : 0 ≤ Ladder.leakage S K := by
    have : 0 < S := by linarith only [hs]
    unfold Ladder.leakage
    positivity
  have he (w : ℝ) (hw : |w-1| ≤ L/i.ε^2) (l : ℕ) (hl' : l < r.k) :
      Screen.Lower a (Screen.form ((Q w l).A z)) (r.t (l+1)) (10*s.δ) := by
    have hh := m.same_start W φ i r B w d a hn l l le_rfl z
    change (m.startAt i r B w d a hn l l).A (m.data W φ i r l z) = (Q w l).A z at hh
    rw [← hh]
    exact m.replay_gap i r B w d hn l hG fit hg hp good _
      (base_clipped i B w d l hl hb hw _) l hl'
  have hh (p : Address) : 0 ≤ rowSize r F G' p := by
    unfold rowSize
    split
    · exact div_nonneg (abs_nonneg _) (r.pos _).le
    exact le_rfl
  suffices rowSize r F G' (k,x) ≤ S^(Ladder.price K)*|v-c| by
    change (if k < r.k then |H v z k x - H c z k x|/r.t (k+1) else 0) ≤ _ at this
    rw [if_pos hk,div_le_iff₀ (r.pos _)] at this
    exact this.trans_eq (by ring)
  apply Ladder.bound hs (abs_nonneg _) (row_ceiling r F G') hh h.1
  rintro ⟨l,y⟩ Y M hY hM h₁ h₂
  have h₀ : 0 ≤ S^2*(|v-c| + Y + Ladder.leakage S K * M) := by positivity
  by_cases hl' : l < r.k
  · by_cases hy : y ∈ activeUnion F G' l
    · obtain ⟨h₃,h₄⟩ := h.2 l hl' c (Or.inl rfl)
      obtain ⟨h₅,h₆⟩ := h.2 l hl' v (Or.inr rfl)
      refine le_trans ?_ (m.step_price i r hU.1.le hS hl' hY hM hE (v-c))
      exact m.score_row i r hn a F G' hl' hy hY hM hE h₁ h₂ hU.2 hU.1.le norms
        (Q c l) (Q v l) z (m.input W r n l) (he c hc l hl') (he v hv l hl')
        (m.accumulated_eq W φ i r d a hn c v l z) h₃ h₅ h₄ h₆
        (m.mask_eq W φ i r d a hn c z l) (m.mask_eq W φ i r d a hn v z l)
    · have hF : F l y = 0 := Classical.byContradiction fun hF => hy (Or.inl hF)
      have hG' : G' l y = 0 := Classical.byContradiction fun hG' => hy (Or.inr hG')
      simpa only [rowSize,if_pos hl',hF,hG',sub_self,abs_zero,zero_div] using h₀
  simpa only [rowSize,if_neg hl'] using h₀

end Critical.Shield.Method


