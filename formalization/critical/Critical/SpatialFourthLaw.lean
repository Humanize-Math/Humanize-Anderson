import Critical.SpatialFourthExpense
import Critical.SpatialFourthRows

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology ContinuousMap
open Classical
local instance spatialFourthLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup)


theorem thin_law (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H) :
    ∃ K γ₀ : ℝ, 0 ≤ K ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
      let p := Locked.physical W φ m L B N i c x hG hn r
      Start φ (Seed.copy W 0) q.setup L B N i → |c-1| ≤ L/i.ε^2 →
      Principal (matrixKinetic G hG) → Regular p → ∀ {k : ℕ}, k ≤ r.k →
      (∀ j < k, p.trusted (supply P) j) →
      (supply P).real {z | ¬ ThinPrefix r
        (m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c z)
        k (Real.exp (γ*N)+2) K} ≤ Real.exp (-H*N) := by
  obtain ⟨D,C,b,hC,hb',hs⟩ := Alarm.OffBall.Collar.frozen_trials m prof
  obtain ⟨R,hr,hstab⟩ := m.uniform_stability D
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos) hC hb'
  obtain ⟨J,hJ⟩ := exists_nat_gt ((H+9)/(β/2))
  have hd := Cloud.toll_pos J 1
  let K := (J:ℝ)*(2*(m.spreadAt φ L B R+1)+1)^4
  refine ⟨K,4/(Cloud.toll J 1:ℝ),by unfold K; positivity,by positivity,?_⟩
  intro γ hγ he
  have hh : (Cloud.toll J 1:ℝ)*γ ≤ 4 := (le_div_iff₀' hd).mp he
  filter_upwards [hs,Cloud.exponential_fee q.setup hH J 1 hγ hh,
    eventually_ge_atTop (0:ℝ)] with N hN hcost h₁
  intro i c x G hG hn r p hp hm hpr hv k hk ht
  have hi := hp.low
  have hcount (j) (hj : j < r.k) : ((r.tiles j).n:ℝ) ≤ Real.exp (5*i.length) :=
    cell_count r j hj hl hb hi h₁ hp.offset q.setup.short
  let F := m.masksAt W φ i r (matrixKinetic G hG) (matrixHeat G hG) hn c
  let A := Real.exp (γ*N)+2
  have ha : 0 < A := by unfold A; positivity
  have hw : m.lockedPlaced i r hn hG c R := fun j hj =>
    hstab i r B c (matrixKinetic G hG) (matrixHeat G hG) hn j hj
      (hN i r _ hG hn hp.low hl hb hm rfl hpr j hj)
  have he' : Real.exp (-(β/2*J)*i.length) ≤ Real.exp (-(H+9)*i.length) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) i.length_pos.le)
    exact ((div_lt_iff₀' (half_pos q.beta)).mp hJ).le
  have he₁ := hcost r i.length hi 1 A zero_le_one
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha.le (by rw [pow_one])
  rw [one_mul] at he₁
  refine le_trans (thin_union r hk (supply P) F (Real.exp_pos _).le
    (by positivity) hcount ?_) he₁
  intro j hj u
  exact (m.thinned_row W φ i r hn hG hl hb hr hw hv ht (hj.trans_le hk)
    (Nat.lt_of_succ_lt hj) u ha).trans (mul_le_mul_of_nonneg_left he' (by positivity))

end Critical.Shield.Method
