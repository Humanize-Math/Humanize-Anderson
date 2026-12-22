import Critical.RingsRayCost

/-! Propagation along the finite chains of active decisions, including
the Rayleigh branch on both histories. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance ringsMixedClusterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N n L B c v S D Y M E U : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N (micro L B i))
  (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)

def MixedCluster (c v S D : ℝ) (K : ℕ) (z : Space Ω) : Prop :=
  let F := m.masksAt W φ i r d a hn v z
  let G := m.masksAt W φ i r d a hn c z
  let Q := fun w k => (m.live W φ i r B w d a hn k).start
  (∀ x, ¬ Ladder.chain (m.edge r n D F G) (K+1) x) ∧
    ∀ k < r.k, ∀ w, w = c ∨ w = v →
      Rings.RaySparse i r hn (sensorRef s a) F G D (Ladder.leakage S K) k ((Q w k).A z)
        (m.width.B*Real.sqrt (r.t (k+1))) ∧
      m.sparseProbes i r hn (sensorRef s a) F G D (Ladder.leakage S K) k ((Q w k).A z)

theorem mixed_nonneg (hu : 0 ≤ U) : 0 ≤ m.mixedCost U := by
  have h := m.pos
  have := s.pos
  unfold mixedCost switchCost
  positivity

theorem mixed_price (hu : 0 ≤ U) (hS : m.mixedCost U*(1+r.k*s.M) ≤ S^2)
    {k : ℕ} (hk : k < r.k) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hE : 0 ≤ E) (b : ℝ) :
    m.mixedCost U*(|b| + k*s.M*(Y+E*M)) ≤ S^2*(|b| + Y + E*M) := by
  have hm := s.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ |b| + Y + E*M))
  rw [mul_assoc (m.mixedCost U)]
  apply mul_le_mul_of_nonneg_left _ (m.mixed_nonneg hu)
  have hk' : (k : ℝ) ≤ r.k := Nat.cast_le.mpr hk.le
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' hm)
    (by positivity : 0 ≤ Y+E*M)
  linarith only [hp,mul_nonneg (by positivity : 0 ≤ (r.k:ℝ)*s.M)
    (abs_nonneg b),hY,mul_nonneg hE hM]

variable {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem mixed_bound (hw' : m.width.B ≤ m.C*n)
    (hl : 0 ≤ L) (hb : 0 < B) (fit : Fits s N n m.width.B)
    (hg : d.D = (matrixKinetic G hG).D) (hp : Principal d) (good : s.Good N n)
    (norms : ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    {K : ℕ} (hs : 2 ≤ S) (hS : m.mixedCost switch_exists.choose*(1+r.k*s.M) ≤ S^2)
    {z : Space Ω} (h : m.MixedCluster W φ i r d (matrixHeat G hG) hn c v S D K z)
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
      refine le_trans ?_ (m.mixed_price i r hU.1.le hS hl' hY hM hE (v-c))
      exact m.mixed_row i r hn a F G' hl' hw' hy hY hM hE h₁ h₂ hU.2 hU.1.le norms
        (Q c l) (Q v l) z (m.input W r n l) (he c hc l hl') (he v hv l hl')
        (m.accumulated_eq W φ i r d a hn c v l z) h₃ h₅ h₄ h₆
        (m.mask_eq W φ i r d a hn c z l) (m.mask_eq W φ i r d a hn v z l)
    · have hF : F l y = 0 := Classical.byContradiction fun hF => hy (Or.inl hF)
      have hG' : G' l y = 0 := Classical.byContradiction fun hG' => hy (Or.inr hG')
      simpa only [rowSize,if_pos hl',hF,hG',sub_self,abs_zero,zero_div] using h₀
  simpa only [rowSize,if_neg hl'] using h₀

section Rows
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c v S a : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem mixed_eventually : ∀ᶠ S : ℝ in atTop, ∀ {N τ : ℝ} (r : Mesh q.setup N τ),
    N ≤ 2*S → m.mixedCost switch_exists.choose*(1+r.k*q.M) ≤ S^2 := by
  have hu := m.mixed_nonneg switch_exists.choose_spec.1.le
  have hm : 0 ≤ q.M := q.setup.nonneg
  have hk := q.setup.loss.pos
  let C := m.mixedCost switch_exists.choose * (1+2*q.setup.loss.K*q.M)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C] with S hs hC
  intro N τ r hN
  have hh : (r.k:ℝ) ≤ q.setup.loss.K*(2*S) :=
    r.count.trans (mul_le_mul_of_nonneg_left hN hk.le)
  refine le_trans (b := C*S) ?_ (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hC (zero_le_one.trans hs))
  unfold C
  rw [mul_assoc (m.mixedCost _)]
  apply mul_le_mul_of_nonneg_left _ hu
  linarith only [hs,mul_le_mul_of_nonneg_right hh hm]


end Rows
end Critical.Shield.Method
