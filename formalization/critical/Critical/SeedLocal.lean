import Critical.SeedPaint
import Critical.SeedPacking
import Critical.SeedPlan

/-! A single geometric covering for each squared radius. The cells
are disjoint by construction. Their enlargements need not be disjoint.
The Bernoulli comparison now only tests the source integral on the event
of an actual nonzero mask and the weight on a fixed enlarged ball. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {β N τ a t : ℝ} {q : Plan β}

def Cover.expanded (p : Cover (Real.sqrt t)) (ht : 0 < t) (hu : t ≤ 1) (ha : 0 < a) :
    Regions p.n t := by
  have hw := Real.sqrt_pos.mpr ht
  have hb : Real.sqrt t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa⟩
  exact {
    E := p.region a
    M := (2*a+1)^4
    B := 1
    pos := ⟨by positivity,zero_le_one⟩
    measurable := fun _ => Metric.isOpen_ball.measurableSet
    overlap := p.overlap hw hb ha
    number := count_half ht (p.number hw hb) }

def deviation (i : Cutoff) (x τ t : ℝ) :=
  Real.exp (-(8/3)*(49/50)*i.length*(1+x-elapsed i τ t))

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {i : Cutoff} {x : ℝ} {r : Mesh q.setup N τ} {j : ℕ}

structure OneSite (μ : Measure Z) [IsProbabilityMeasure μ] (q : Plan β)
    (i : Cutoff) (x : ℝ) (r : Mesh q.setup N τ) (j : ℕ)
    (l : CutLayer Z (r.tiles j).n) (b : CellsData Z (r.tiles j).n) : Prop where
  activation : ∀ a, μ.real (b.event a) ≤ deviation i x τ (r.t (j+1))
  average : Local μ l b ((r.tiles j).region (q.R*N))
    (q.A N (r.t (j+1))) q.δ ((r.t (j+1))^2*Real.exp (-N))

theorem OneSite.comparison {L : ∀ k, CutLayer Z (r.tiles k).n}
    {b : CellsData Z (r.tiles j).n} (h : OneSite μ q i x r j (L j) b)
    (hj : j < r.k) (ht : t ∈ Set.Icc (0:ℝ) 1) (hN : 1 ≤ N)
    (hk : (L j).K = b.K) (he : (L j).t = r.t (j+1))
    (hl : Real.exp (-6*N) ≤ τ)
    (hr : ∀ ω, ∃ d : Run L ω r.k (Real.exp (2*β*N)) q.δ q.setup.potential,
      q.setup.potential / d.τ ≤ Real.exp (6*N))
    (ha : ∃ f : ActiveRadius β N, f.w^2 = r.t (j+1) ∧
      f.p = min 1 (deviation i x τ (r.t (j+1)))) :
    q.setup.loss.Comparison β N (r.t (j+1))
      (traceMean μ (((L j).layer μ).level.Y N))
      (siteMean μ ((L j).layer μ).level.R) t := by
  have hp := r.pos (j+1)
  have hu := r.unit (j+1) hj
  have hR := mul_pos q.spread (zero_lt_one.trans_le hN)
  let e := (r.tiles j).expanded hp hu hR
  have ha' := (q.A_pos hN hp).le
  have hnum := (r.tiles j).number (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa⟩)
  have hh (a) : μ.real (b.event a) ≤ min 1 (deviation i x τ (r.t (j+1))) :=
    le_min ((measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one)
      (h.activation a)
  have hc : e.price q.δ (q.A N (r.t (j+1))) ≤ q.setup.loss.factor N*(r.t (j+1))⁻¹ :=
    q.price hN hp
  have hs : Local μ (L j) b e.E (q.A N (r.t (j+1))) q.δ
      ((r.t (j+1))^2 * Real.exp (-N)) := h.average
  let e' : Regions (r.tiles j).n (L j).t :=
    ⟨e.E,e.M,e.B,e.pos,e.measurable,e.overlap,by rw [he]; exact e.number⟩
  have hc' : e'.price q.δ (q.A N (r.t (j+1))) ≤ q.setup.loss.factor N*(L j).t⁻¹ :=
    hc.trans_eq (by rw [he])
  obtain ⟨f,hf,hf'⟩ := ha
  apply (congrArg (fun u => q.setup.loss.Comparison β N u
    (traceMean μ (((L j).layer μ).level.Y N))
    (siteMean μ ((L j).layer μ).level.R) t) he).mp
  refine compared μ (L j) b _ _ ht q.setup.loss hk e' hc' ha'
    (total_fee hp (count_small hp hnum)) hh ⟨f,hf.trans he.symm,hf'⟩ hs ?_
  intro m ω
  exact overlap (hr ω).choose j hj m hN ((hl.trans (r.first _ hj)).trans_eq he.symm)
    (hr ω).choose_spec e' ha'

end Critical.Seed
