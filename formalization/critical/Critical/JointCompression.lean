import Critical.JointFull
import Critical.JointCluster
import Critical.LocalUpperDistance
import Critical.DecayMatrixCost

/-! Uniform compression on the entire mesh. The error is exponentially
small in the integer cutoff, while a fixed power suffices for the
finite-chain argument. The full-domain optimization is obtained by
using an outer ball containing the torus. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 95000

private theorem universal_ball (R : ℝ) (y : UnitTorus) :
    testing (max R 1) y = Set.univ := by
  refine Set.eq_univ_of_forall fun x => Metric.mem_closedBall.mpr ?_
  refine le_trans ?_ (le_max_right _ _)
  apply (dist_pi_le_iff zero_le_one).2
  intro i
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period 1 (x := x i - y i) one_ne_zero
  rw [abs_one] at h
  exact h.trans (by norm_num)

private theorem exponential {δ C d R : ℝ} (hd : 0 < d) (hr : 0 < R) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ n S : ℝ, N/2 ≤ n → 0 < S → S ≤ N → 0 ≤ δ → 0 ≤ C →
      δ*(C*Real.exp (-d*(R*n))) ≤ Ladder.leakage S k / 4 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (Ladder.power k)
    (d*R/2) (by positivity)).const_mul (8*δ*C)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with N hN
  intro n S hn hs ht hδ hc
  rw [Real.rpow_natCast] at hN
  have he : Real.exp (-d*(R*n)) ≤ Real.exp (-(d*R/2)*N) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hn (mul_pos hd hr).le])
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ hs.le ht (Ladder.power k)) he (Real.exp_pos _).le
      (pow_nonneg (hs.le.trans ht) _)) (by positivity : 0 ≤ 8*δ*C)
  rw [Ladder.leakage,le_div_iff₀ (by norm_num : (0:ℝ) < 4),← one_div,
    le_div_iff₀ (by positivity : 0 < 2*S^(Ladder.power k))]
  exact (le_of_eq (by ring)).trans (hb.trans hN)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β : ℝ} {s : Setup β} (m : Method s)

def Compressed (K : ℕ) (N : ℝ) : Prop :=
  ∀ {L B c : ℝ} (i : Cutoff) (r : Mesh s N (micro L B i))
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
    N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
    Principal (matrixKinetic G hG) →
    ∀ k < r.k, ∀ z : Space Ω, ∀ S : ℝ, 0 < S → S ≤ N →
    let a := matrixHeat G hG
    let A := (m.live W φ i r B c (matrixKinetic G hG) a hn k).start.A z
    Nonempty (Alarm.Stage (sensorRef s a) A (r.t (k+1)) (10*s.δ)) ∧
      ∃ ε : ℝ, 0 ≤ ε ∧ 10*s.δ*ε ≤ Ladder.leakage S K/4 ∧
        m.fullCompression i r (n := (⌊i.length⌋₊:ℝ)) (sensorRef s a) ε k A

theorem compressed (h : m.Profiles) (K : ℕ) :
    ∀ᶠ N in atTop, m.Compressed W φ K N := by
  obtain ⟨b,U,hb,hloc⟩ := h
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hcomp⟩ := Decay.ritz_uniform hd hD' hb hα U
  obtain ⟨T,ht⟩ := s.good
  filter_upwards [meshes hloc s,fits s m.width.B, fits s (2*Real.pi),
    eventually_ge_atTop T,eventually_ge_atTop 2,
    exponential (δ := 10*s.δ) (C := C) hd' m.size K] with N h₁ h₂ h₃ h₄ h₅ h₆
  intro L B c i r G hG hn hN hl hB hc hp k hk z S hS hS' a A
  let t := r.t (k+1)
  let w := Real.sqrt t
  let n : ℝ := ⌊i.length⌋₊
  let v := matrixKinetic G hG
  let Q := m.startAt i r B c v a hn k k
  let u := m.data W φ i r k z
  have hA : Q.A u = A := m.same_start W φ i r B c v a hn k k le_rfl z
  rw [← hA]
  have fit := h₂ i hN
  have good := ht N h₄ i hN
  have ht' := r.pos (k+1)
  have hg : Screen.Lower a (Screen.form (Q.A u)) t (10*s.δ) :=
    m.replay_gap i r B c v hn k hG fit rfl hp good u (base_clipped i B c v k hl hB hc u) k hk
  have ha : Allowed s a (sensorRef s a) := Or.inr rfl
  have hs := ha.above.lower ht' hg
  refine ⟨Alarm.stage Q u ht' hd hs,C*Real.exp (-d*(m.C*n)),by positivity,
    h₆ n S ?_ hS hS' hd.le hC.le,?_⟩
  · unfold n
    linarith only [h₅,hN,Nat.lt_floor_add_one i.length]
  intro y j
  have hw : 0 < w := Real.sqrt_pos.mpr ht'
  have hu : w ≤ 1 := Real.sqrt_le_one.mpr (r.unit _ hk)
  have hz : Q.ref.D = v.D := congrArg Kinetic.D (m.base_ref i r B c v a hn k k)
  have hv : Decay.Prepared (Q.V u) w (max heatCost D) :=
    Decay.Prepared.mono (m.replay_cost i r B c v a hn k fit good k hk u) (le_max_left _ D)
  have hc' : Decay.KernelCost (sensorRef s a) w α (max heatCost D) := by
    obtain ⟨H,hH,hh⟩ := ha.matrix (G := G) (hG := hG)
    rw [hh]
    intro ψ κ hψ hκ
    exact (hmat hH hw hu ((h₃ i hN).patch r _ hk) hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have he : w^2 = r.t (k+1) := Real.sq_sqrt ht'.le
  have hg' : Screen.Lower (sensorRef s a) (Screen.form (Q.A u)) (w^2) (10*s.δ) := by rw [he]; exact hs
  let R := m.C*n*w
  have hh := hcomp hw hu Q u hG hz hv (sensorRef s a) hc' hg' y ((m.probes w).p j y)
    (h₁ r k hk y j) R (max R 1)
  rw [he,min_eq_left (le_max_left _ _), universal_ball,
    show R/w = m.C*n from mul_div_cancel_right₀ _ hw.ne'] at hh
  exact hh

end Critical.Shield.Method
