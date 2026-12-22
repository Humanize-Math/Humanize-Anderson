import Critical.LocalFees
import Critical.LocalParam
import Critical.LocalUpperPhysical

/-! The actual two-tape experiment and the good-anchor estimate suffice
for the site bound. The real-coordinate expectation, the nonnegative
reference charge, and the failed-anchor contribution are derived here. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ)

def PricedSites (M err : ℝ) : Prop :=
  ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∀ t : Fin (r.tiles j).n,
    ∃ p : Parametrization (m.pairLaw W φ i r j t n p₀),
      p.paid M err ∧
      p.successful (m.jumpCost i r B c d a hn j t) (m.spectralCost i r B c d a hn j t (E t) A δ)

def TestedSites (err : ℝ) : Prop :=
  m.PricedSites W φ i r B c d a hn j E A δ (m.price i r B c d a hn j) err

theorem site_average (hE : ∀ t, MeasurableSet (E t)) (ha : 0 ≤ A)
    (hi : ∀ t x, Integrable (Seed.weight (E t) A δ (r.t (j+1))
      ((m.staged i r B c d a hn j j).sample x)) ((supply P).map (m.data W φ i r j)))
    {M err : ℝ} (hc : ∀ t z, m.jumpCost i r B c d a hn j t z ∈ Set.Icc (0:ℝ) M)
    (h : m.PricedSites W φ i r B c d a hn j E A δ M err) :
    m.Refreshed W φ i r B c d a hn j E A δ err := by
  intro p₀ hp t
  obtain ⟨p,hp',hh⟩ := h p₀ hp t
  obtain ⟨hu,hu'⟩ := m.jumpCost_integral W φ i r B c d a hn j t hp
  obtain ⟨hv,hv'⟩ := m.spectralCost_integral W φ i r B c d a hn j t hp (hE t) A δ (hi t)
  have hn' := hc t ((fun _ => false),0,0)
  rw [← hu',← hv']
  exact p.certificate (m.jumpCost_measurable i r B c d a hn j t)
    (m.spectralCost_measurable i r B c d a hn j t (hE t) A δ)
    hu hv (hn'.1.trans hn'.2) (hc t) (m.spectralCost_nonneg i r B c d a hn j t (E t) ha δ) hp' hh

private theorem ref_integrable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {k : ℕ} (l : CutLayer Z k)
    (e : Regions k l.t) (N δ : ℝ) {A : ℝ} (ha : 0 ≤ A) (x : Cells.Mask k)
    (ho : ∀ ω, TraceOverlap (fun i => Seed.weight (e.E i) A δ l.t (l.sample x) ω)
      (1+((l.layer μ).level.Y N x ω)) (e.price δ A)) (i : Fin k) :
    Integrable (Seed.weight (e.E i) A δ l.t (l.sample x)) μ := by
  have hh := ((integrable_const (1:ℝ)).add ((l.layer μ).level.integrable N x)).const_mul
    (e.price δ A)
  refine hh.mono' (weight_measurable _ (e.measurable i) _ _ l.time _).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (weight_nonneg _ ha _ _ _ _)]
  exact (Finset.single_le_sum (f := fun a => Seed.weight (e.E a) A δ l.t (l.sample x) ω)
    (fun _ _ => weight_nonneg _ ha _ _ _ _) (Finset.mem_univ i)).trans (ho ω).bound

theorem priced_local {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal d) (good : s.Good N n)
    (hc : ∀ u, τ*‖(base i B c d j).V u‖ ≤ 1/8)
    (hl : Real.exp (-6*N) ≤ τ) (hv : s.potential/τ ≤ Real.exp (6*N))
    (hn' : 1 ≤ n) (hj : j < r.k) (e : Regions (r.tiles j).n (r.t (j+1))) (ha : 0 ≤ A)
    {M err : ℝ} (hM : ∀ t z, m.jumpCost i r B c d (matrixHeat G hG) hn j t z ∈ Set.Icc (0:ℝ) M)
    (h : m.PricedSites W φ i r B c d (matrixHeat G hG) hn j e.E A s.δ M err) :
    Seed.Local (supply P) (m.live W φ i r B c d (matrixHeat G hG) hn j)
      (m.cellsAt W φ i r B c d (matrixHeat G hG) hn j) e.E A s.δ err := by
  let a := matrixHeat G hG
  let b := base i B c d j
  let f := (m.replay r a j n).flow r hn b
  let μ := (supply P).map (m.data W φ i r j)
  haveI : IsProbabilityMeasure μ :=
    isProbabilityMeasure_map (m.data_measurable W φ i r j).aemeasurable
  have hN : 1 ≤ N := by linarith only [good.1.2.1]
  apply m.local_of_refresh W φ i r B c d a hn j e.E A s.δ hn' hj e.measurable
  refine m.site_average W φ i r B c d a hn j e.E A s.δ e.measurable ha ?_ hM h
  intro t x
  refine ref_integrable μ (f.layer b j) e N s.δ ha x ?_ t
  intro u
  let z := f.run b u hp (hc u) good (m.replay_geometry i r B c d hn j hG fit hg u)
  exact Seed.overlap z j hj x hN (hl.trans (r.first _ hj)) hv e ha

theorem tested_local {G : KineticMatrix} (hG : matrixCube G (1/8))
    (fit : Fits s N n m.width.B) (hg : d.D = (matrixKinetic G hG).D)
    (hp : Seed.Principal d) (good : s.Good N n)
    (hc : ∀ u, τ*‖(base i B c d j).V u‖ ≤ 1/8)
    (hl : Real.exp (-6*N) ≤ τ) (hv : s.potential/τ ≤ Real.exp (6*N))
    (hn' : 1 ≤ n) (hj : j < r.k) (e : Regions (r.tiles j).n (r.t (j+1))) (ha : 0 ≤ A)
    {err : ℝ}
    (h : m.TestedSites W φ i r B c d (matrixHeat G hG) hn j e.E A s.δ err) :
    Seed.Local (supply P) (m.live W φ i r B c d (matrixHeat G hG) hn j)
      (m.cellsAt W φ i r B c d (matrixHeat G hG) hn j) e.E A s.δ err :=
  m.priced_local W φ i r B c d hn j A hG fit hg hp good hc hl hv hn' hj e ha
    (m.jumpCost_bound i r B c d (matrixHeat G hG) hn j) h

end Method
end Critical.Shield
