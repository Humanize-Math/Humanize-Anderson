import Critical.TransitBorderRank
import Critical.TransitBorderSample
import Critical.TransitBorderFailures

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderPayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


private theorem clipped (hl : 0 ≤ L) (hb : 0 < B) (hg : Facts m φ N i ι n L B)
    (hm : |c-1| ≤ L/i.ε^2) (d : Kinetic) (z : Tape j) :
    micro L B ι * ‖(base i B c d j).V z‖ ≤ 1/8 := by
  have hh : ‖(base i B c d j).V z‖ ≤ |c-1| + B/i.ε^2 := by
    change ‖-initialEffectivePotential B i.strength i.ε (c-1) (z 0)‖ ≤ _
    rw [norm_neg,add_comm |c-1|]
    exact initialEffectivePotential_norm_le hb.le _ _ _
  exact (mul_le_mul_of_nonneg_left hh (micro_pos hl hb ι).le).trans (initial φ i ι m hl hb hg hm)

theorem pay (hl : 0 ≤ L) (hb : 0 < B) (basis : m.ReadyBasis φ L B) :
    ∀ᶠ N in atTop, ∀ i ι : Cutoff, N = (⌊ι.length⌋₊:ℝ)+1 →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-180*N) →
      Real.exp (-6*N) ≤ micro L B ι → q.setup.potential/micro L B ι ≤ Real.exp (6*N) →
      ∀ (hn : 0 < (⌊ι.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B ι)) (j : ℕ), j < r.k →
      Facts m φ N i ι ⌊ι.length⌋₊ L B →
      ∀ (c : ℝ) {G : KineticMatrix} (hG : matrixCube G (1/8)),
      |c-1| ≤ L/i.ε^2 → Seed.Principal (matrixKinetic G hG) →
      let d := matrixKinetic G hG
      let a := matrixHeat G hG
      Seed.Local (supply P) (m.live W φ i r B c d a hn j)
        (m.cellsAt W φ i r B c d a hn j)
        ((r.tiles j).region (q.R*N)) (q.A N (r.t (j+1))) q.δ
        ((r.t (j+1))^2*Real.exp (-5*N)) := by
  obtain ⟨e⟩ := constants m (enlarge (m.separation φ L B))
  obtain ⟨T,ht⟩ := eventually_atTop.mp e.tuning
  filter_upwards [enough W φ m L B,rank φ m L B 6,jump_cost φ m L B,
    eventually_ge_atTop (T+1),eventually_ge_atTop (1:ℝ)] with N hm hr hjump hT hN
  intro i ι hM hc he hv hn r j hj hg c G hG hmass hk d a
  let n : ℝ := ⌊ι.length⌋₊
  have hs := safe_cells W φ i ι m r c hn j hG hl hb hg basis hk hmass hj e
    (ht n (by linarith only [hM,hT]))
    (fun t x y => hr i ι hn r j hj hg
      ((m.replay r a j n).paint r hn (base i B c d j)) (base i B c d j) x t y)
  have h := hm i ι hM hc hn r j hj hg c d a _ _ _ hs
  let u := (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj)
    (mul_pos q.spread (zero_lt_one.trans_le hN))
  refine m.priced_local W φ i r B c d hn j _ hG hg.fits rfl hk hg.good
    (clipped φ i ι m c j hl hb hg hmass d) he hv hg.rate.large hj u
    (q.A_pos hN (r.pos _)).le (hjump i ι hn r j hj hg c d _) ?_
  intro p₀ hp t
  obtain ⟨p,hp',h₀⟩ := h p₀ hp t
  exact ⟨p,p.pay_five hN hn.le hg.high (he.trans (r.first _ hj)) hp',h₀⟩

end Critical.Shield.Method.Vary.Border
