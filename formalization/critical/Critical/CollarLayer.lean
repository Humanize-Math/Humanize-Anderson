import Critical.CollarPrepared
import Critical.DecayFlow

/-! The reference gap is taken at half the actual layer time.
It holds for every Bernoulli mask, including both choices at the
distinguished site. All earlier corrections enter the same budget. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {Z : Type} [MeasurableSpace Z] {n β N τ : ℝ} {s : Setup β}
  (p : Paint Z) (r : Mesh s N τ) (hn : 0 < n) (d : Sample Z)

theorem half_gap {cells : ℕ → ℕ} {l : ∀ i, CutLayer Z (cells i)}
    {ω : Z} {k : ℕ} {D δ B : ℝ} (h : Run l ω k D δ B)
    (hd : 0 ≤ δ) (j : ℕ) (hj : j < k) (x : Cells.Mask (cells j))
    (ht : 0 < t) (he : 2*t = (l j).t) :
    Screen.Lower Screen.iso (Screen.form (((l j).sample x).A ω)) t δ := by
  intro u
  have hh := h.partial_gap j hj x t ht he u
  rw [← Screen.corr_iso ht,← inner_conj_symm _ (((l j).sample x).A ω u),Complex.conj_re,
    ← inner_conj_symm (u:UnitTorusL2) (Screen.corr Screen.iso t u),Complex.conj_re] at hh
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hd] : δ ≤ 5*δ)
    ht.le) (sq_nonneg _)).trans hh

theorem layer_ready (hn' : 2 ≤ n) (j : ℕ) (hj : j < r.k)
    (x : Cells.Mask ((p.flow r hn).cells j)) (ω : Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8))
    (href : (((p.flow r hn).layer d j).sample x).ref.D = (matrixKinetic G hG).D)
    (h₀ : Decay.Prepared (d.V ω) (Real.sqrt (r.t (j+1)/2)) 0)
    {B : ℝ} (hb : ((j+1:ℕ):ℝ)*Decay.fee s.M n ≤ B)
    {D Y : ℝ} (h : Run ((p.flow r hn).layer d) ω r.k D s.δ Y) :
    Ready hG (((p.flow r hn).layer d j).sample x) ω (Real.sqrt (r.t (j+1)/2)) B s.δ := by
  have ht := half_pos (r.pos (j+1))
  refine ⟨href,Decay.prepared p r hn d hn' j hj x ω h₀ hb,?_⟩
  rw [Real.sq_sqrt ht.le]
  exact half_gap h s.pos.le j hj x ht (by change 2*(r.t (j+1)/2) = r.t (j+1); ring)

end Critical.Collar
