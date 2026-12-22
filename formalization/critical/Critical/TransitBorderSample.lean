import Critical.TransitBorderSelect

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


/-- Replay the original law, while taking the geometric radius and
the mesh at the previous integer cutoff. -/
theorem safe_cells (hl : 0 ≤ L) (hb : 0 < B) (hg : Facts m φ N i ι n L B)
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
  let R := m.lineRadius φ ι r n j
  let b := replay φ i ι m r j e hl hb hg hj basis.normalized z c d a 0
  have hc := initial φ i ι m hl hb hg hm
  have hd : (e.pars hg.rate.large (r.pos (j+1))).δ/2 ≤ 10*q.setup.δ := by
    change 20*q.setup.δ/2 ≤ _
    exact le_of_eq (by ring)
  obtain ⟨hv,hV⟩ := e.precision m φ ι r j hg.rate.large z
  obtain ⟨hs,hA⟩ := ht hg.rate.large (r.pos (j+1))
  have hR : 0 < R := Constants.line_pos m φ ι r j hn
  have hw : 0 < w := Real.sqrt_pos.mpr (half_pos (r.pos _))
  obtain ⟨p,h₀,h₁,h₂,h₃⟩ := b.certificate W φ t hp z hG rfl rfl hk hg.fits hg.good hj hd hb hc
    hs (R := R) (w := w) rfl hw hR hv hV (e.total ι r j hg.rate.large hg.low hj)
    (le_trans (by norm_num : (1:ℝ) ≤ 2) e.scale) (hA N hg.low)

  letI : MeasurableSpace p.X := p.space
  refine ⟨p,h₀.trans_le hg.rate.unit,h₁,by rw [h₂,measureReal_empty]; exact (Real.exp_pos _).le,?_⟩
  have he := m.read_exterior W φ i r B c d a hn j t p hp hg.rate.large hj
    (padding_bound φ i ι m r j hl hb hg hj)
  filter_upwards [he] with y hy _ hclear hjitter
  rw [h₀]
  have hpos := r.pos (j+1)
  have hlower : Real.exp (-5*n) ≤ w^2 := by
    unfold w
    rw [Real.sq_sqrt (half_pos hpos).le]
    exact hg.floor.trans (div_le_div_of_nonneg_right (r.first _ hj) (by norm_num))
  have hs' := sizes (m.separation_pos φ L B) basis.spread hg.period hg.low hg.high
    hw hlower (width_bounds hpos).1 (width_bounds hpos).2 (hg.room r _ hj) z
  exact m.line_cost i r B c hn j φ t hG hg.fits hg.good hg.first hk hb hc hj
    hg.uniform hs' hg.rate rfl (support_bound φ i ι m r j hl hb hg hj)
    (margin hl hb i (hg.delay.trans (r.first _ hj)) hg.rate.pos hg.cap) (hg.price _ hpos)
    (fun v => p.read (y.1,v)) y.2 (h₃ y hclear hjitter) hy (hr t (p.read y).1)

end Critical.Shield.Method.Vary.Border
