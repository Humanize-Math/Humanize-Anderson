import Critical.CollarTransfer
import Critical.LocalFailures

/-! The disintegration need only preserve the source field on
the good interval. Exterior agreement at its left endpoint follows
from the actual pair law. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))

open Collar

variable (p : Parametrization (m.pairLaw W φ i r j t n p₀))
local instance : MeasurableSpace p.X := p.space

include hp in
theorem safe_line (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (hq : 32*enlarge (m.separation φ L B) < q.R) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k) (h₀ : p.h = slide n)
    (h₁ : 100*N ≤ p.L) (h₂ : p.bad = ∅) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    let y := (r.tiles j).center t
    (∀ x, RankBound l x t n) →
    (∀ z : p.X × ℝ, Clear i (B/2) ((p.read z).2.1 0) →
      (∀ k ≤ j, ‖jitter r j n k (p.read z).2.1‖ ≤ 1/32) →
      m.Straight i r B c d a hn j φ y (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))
        z.2 (slide n) (fun v => p.read (z.1,v))) →
    m.Safe W φ i r B c d a hn j t ((r.tiles j).region (q.R*N) t) (q.A N (r.t (j+1))) q.δ p := by
  intro d a l y hr hx
  refine ⟨h₀.trans_le hg.rate.unit,h₁,by rw [h₂,measureReal_empty]; exact (Real.exp_pos _).le,?_⟩
  have he := m.read_exterior W φ i r B c d a hn j t p hp hg.rate.large hj
    (m.separation_bound φ i r hl hb hg.rate.large j hj)
  filter_upwards [he] with z hz _ hc hv
  rw [h₀]
  exact m.transfer φ i r c hn j t hG hl hb hg hq hk hm hj (fun v => p.read (z.1,v))
    z.2 (hx z hc hv) hz (hr (p.read z).1)

end Critical.Shield.Method
