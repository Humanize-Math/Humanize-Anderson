import Critical.CollarGrid
import Critical.CollarSite
import Critical.LocalRead

/-! All numerical constraints and all operator constraints hold
uniformly on the scale mesh. The residual condition on an interval
is a statement of equality of continuous fields. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000


variable {β N n L B : ℝ} {q : Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (hn : 0 < n) (j : ℕ) (t : Fin (r.tiles j).n)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

def lineRadius (n : ℝ) (j : ℕ) := enlarge (m.separation φ L B)*n*Real.sqrt (r.t (j+1))

theorem transfer (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (hq : 32*enlarge (m.separation φ L B) < q.R) (hp : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k) (X : ℝ → Experiment j (r.tiles j).n) (b : ℝ) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    let z := (r.tiles j).center t
    m.Straight i r B c d a hn j φ z (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
      b (slide n) X →
    ExteriorAt l (X b).1 t (X b).2.1 (X b).2.2 z (m.separation φ L B*n*Real.sqrt (r.t (j+1))) →
    RankBound l (X b).1 t n →
    Nonempty (Anchor (fun v => m.jumpCost i r B c d a hn j t (X v)) b (slide n)
      (m.spectralCost i r B c d a hn j t ((r.tiles j).region (q.R*N) t)
        (q.A N (r.t (j+1))) q.δ (X b))) := by
  intro d a l z hx he hr
  have ht := r.pos (j+1)
  have hτ : micro L B i*(|c-1| + B/i.ε^2) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (micro_pos hl hb i).le).trans
      (micro_bound hl hb i)
  have h₀ : Real.exp (-5*n) ≤ (Real.sqrt (r.t (j+1)/2))^2 := by
    rw [Real.sq_sqrt (half_pos ht).le]
    exact hg.floor.trans (div_le_div_of_nonneg_right (r.first _ hj) (by norm_num))
  have hs := sizes (m.separation_pos φ L B) hq hg.period hg.low hg.high
    (Real.sqrt_pos.mpr (half_pos ht)) h₀ (width_bounds ht).1 (width_bounds ht).2
    (hg.room r _ hj) z
  exact m.line_cost i r B c hn j φ t hG hg.fits hg.good hg.first hp hb hτ hj
    hg.uniform hs hg.rate rfl (Collar.domain m φ i r hl hb hg.rate.large j hj)
    (margin hl hb i (r.first _ hj) hg.rate.pos hg.cap) (hg.price _ ht) X b hx he hr

end Critical.Shield.Method
