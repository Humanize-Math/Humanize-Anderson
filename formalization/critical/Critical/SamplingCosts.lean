import Critical.SamplingCertificate
import Critical.SamplingCriterion
import Critical.CollarProcess
import Critical.LocalBasis

/-! Payment of every cell using the actual finite tape and its
history of scores. The exceptional set is solely the one prescribed
by the two clipping tests. -/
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


theorem safe_cells (hl : 0 ≤ L) (hb : 0 < B) (hg : Collar.Grid q m φ N i n L B)
    (basis : m.ReadyBasis φ L B) (hk : Principal (matrixKinetic G hG))
    (hm : |c-1| ≤ L/i.ε^2) (hj : j < r.k)
    (e : Constants m (enlarge (m.separation φ L B))) (ht : e.tuned n) :
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let l := m.staged i r B c d a hn j j
    (∀ t x, RankBound l x t n) →
    m.MarginSites W φ i r B c d a hn j ((r.tiles j).region (q.R*N))
      (q.A N (r.t (j+1))) q.δ := by
  intro d a l hr p₀ hp t
  let z := (r.tiles j).center t
  let w := Real.sqrt (r.t (j+1)/2)
  let R := m.lineRadius φ i r n j
  let b := e.actual m φ i r j hl hb hg hj basis.normalized z c d a 0
  have hc : micro L B i*(|c-1| + B/i.ε^2) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (micro_pos hl hb i).le).trans
      (micro_bound hl hb i)
  have hd : (e.pars hg.rate.large (r.pos (j+1))).δ/2 ≤ 10*q.setup.δ := by
    change 20*q.setup.δ/2 ≤ _
    exact le_of_eq (by ring)
  obtain ⟨hv,hV⟩ := e.precision m φ i r j hg.rate.large z
  obtain ⟨hs,hA⟩ := ht hg.rate.large (r.pos (j+1))
  have hR : 0 < R := Constants.line_pos m φ i r j hn
  have hw : 0 < w := Real.sqrt_pos.mpr (half_pos (r.pos _))
  obtain ⟨p,h₀,h₁,h₂,h₃⟩ := b.certificate W φ t hp z hG rfl rfl hk hg.fits hg.good hj hd hb hc
    hs (R := R) (w := w) rfl hw hR hv hV (e.total i r j hg.rate.large hg.low hj)
    (le_trans (by norm_num : (1:ℝ) ≤ 2) e.scale) (hA N hg.low)
  exact ⟨p,m.safe_line W φ i r c hn j t hp hG p hl hb hg basis.spread hk hm hj
    h₀ h₁ h₂ (hr t) h₃⟩

end Critical.Shield.Method
