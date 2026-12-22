import Critical.LoopTensor
import Critical.LoopReserve
import Critical.LoopDeterminant

/-! The determinant test follows from a ten-coordinate remainder
for the physical kinetic matrix and the two cubic equations. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open PAM4D FixedMass Modes MeasureTheory
local notation "X" => Coordinates 4
local notation "I" => Grid 4
variable {Q : KineticMatrix} {k d : I} {τ L T ε ℓ : ℝ}
variable (m : UnitTorusMollifier) {C N δ : ℝ}
variable {G Z : KineticMatrix} {p : Endpoint} {K : ℝ} {m}

theorem Probes.test
    (h : Probes m ε τ Q N δ C)
    (hn : 4096 ≤ N) (hd : δ ≤ 1/100) (hc : 0 ≤ C) (hk : reserve C ≤ K)
    (he : K*N^(-δ) ≤ 1) (hq : p.q ≤ 64/N) (hu : p.D ≤ 1)
    (hb : p.D*|p.b₀-p.q| ≤ p.q*((K/256)*N^(-δ))/3)
    (hG : matrixCube G (2/Real.sqrt N)) (hl : p.D*Real.sqrt G.det = d₀)
    (hv : p.run.value 0 = Real.sqrt (G+Z).det/(d₀*p.b₀))
    (hz : ∀ i j, |Z i j-p.q*tensor m ε τ Q i j| ≤ p.q*(K*N^(-δ))/4096) :
    p.TraceTest K (N^(-δ)) := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have hr : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hs : 2/Real.sqrt N ≤ 1/32 :=
    (div_le_iff₀ (by linarith only [hr])).mpr (by linarith only [hr])
  have hm : Margin p.q p.D p.b₀ (K*N^(-δ)) (2/Real.sqrt N) ((C+1)*N^(1/8:ℝ)) :=
    ⟨p.hq,one_le_mul_of_one_le_of_one_le (by linarith only [hc])
      (Real.one_le_rpow hn' (by norm_num)),he,by positivity,hs,
      small_mixed hn' hd hc hk,small_square hn' hd hc hk hq,hb.trans_eq (by ring),
      det_coefficient (by positivity) hs hG p.hD hu hl⟩
  apply determinant_test hm hG hl hv _ hz
  · have hi := mul_le_mul_of_nonneg_right (reserve_bounds hc hk).1 (Real.rpow_nonneg hp.le (-δ))
    exact h.tensor_trace.trans (by linarith only [hi])
  intro i j
  exact (h.tensor_bound i j).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))

end Critical.TwoLoop.Return.Difference
