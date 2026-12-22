import Critical.NodeComparison
import Critical.CollarTransfer
import Critical.LocalBasis

/-! Scale constraints for the positive observations. -/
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


open Collar.Node

variable {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) {rr : Rates e.budget} {p : Activation rr}
  (o : ActiveRadius e.β (scale m₀))

theorem node_transfer (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (hq : 32*enlarge (m.separation φ L B) < q.R) (hp : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (hd : ∀ x, (matrixKinetic G hG).D (unitTorusDomainConjugation x) =
      unitTorusL2Conjugation ((matrixKinetic G hG).D x))
    (ht' : Small e m₀) (hv : v ∈ Finset.range e.n) (hu : r.t (j+1) ≤ (e.d m₀)^2)
    (ho : o.w^2 = r.t (j+1))
    (hf : multiplier uniformCost q.δ*n^58 ≤ (Node.overlap q.R (scale m₀))⁻¹*(scale m₀)^p.p)
    (hc : Large (4*q.R) uniformCost q.δ n)
    (X : ℝ → Experiment j (r.tiles j).n) (b : ℝ) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    let z := (r.tiles j).center t
    m.Straight i r B c d a hn j φ z (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
      b (slide n) X →
    ExteriorAt l (X b).1 t (X b).2.1 (X b).2.2 z (m.separation φ L B*n*Real.sqrt (r.t (j+1))) →
    Nonempty (ExtraLift.Collar (fun y => |m.difference i r B c d a hn j e m₀ u v t (X y)|)
      b (slide n) (m.chargeAt i r B c d a hn j e m₀ u v t o ((r.tiles j).region (q.R*N) t) (X b))
      (siteFactor p m₀ o (field e m₀ u) (Node.overlap q.R (scale m₀))⁻¹)) := by
  intro d a l z hx he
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
  have hh := Real.sq_sqrt (half_pos ht).le
  exact m.node_cost i r B c hn j e m₀ u v t o φ hG hg.fits hg.good hg.first hp hb hτ hj
    hc hs hg.rate rfl (Collar.domain m φ i r hl hb hg.rate.large j hj)
    (margin hl hb i (r.first _ hj) hg.rate.pos hg.cap) hd ht' hv
    (hh.trans_le ((half_le_self ht.le).trans hu)) (by rw [ho]; exact hh) hf X b hx he

end Critical.Shield.Method
