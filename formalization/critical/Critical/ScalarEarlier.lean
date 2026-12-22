import Critical.ScalarSite
import Critical.SeedLocal

/-! The activation radius may be increased on a prefix. Later levels
keep the old threshold and the same underlying masks. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Readout Modes Function
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {β N τ a t : ℝ} {q : Plan β}


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {i : Cutoff} {x : ℝ} {r : Mesh q.setup N τ} {j : ℕ}

structure Earlier (μ : Measure Z) [IsProbabilityMeasure μ] (q : Plan β)
    (i : Cutoff) (x : ℝ) (r : Mesh q.setup N τ) (j : ℕ)
    (l : CutLayer Z (r.tiles j).n) (b : CellsData Z (r.tiles j).n) : Prop where
  activation : ∀ a, μ.real (b.event a) ≤ deviation i x τ (r.t (j+1))
  average : Local μ l b ((r.tiles j).region (q.R*N))
    (q.A N (r.t (j+1))) q.δ ((r.t (j+1))^2*Real.exp (-5*N))

theorem Earlier.comparison {L : ∀ k, CutLayer Z (r.tiles k).n}
    {b : CellsData Z (r.tiles j).n} (h : Earlier μ q i x r j (L j) b)
    {v σ : ℝ} (hσ : 0 < σ) (hσ' : σ⁻¹^2 ≤ Real.exp (4*N))
    {D : Fin (r.tiles j).n → Cells.Mask (r.tiles j).n → ℝ}
    (hd : ∀ i x, 0 ≤ D i x ∧ D i x ≤ σ⁻¹^2*siteMean μ ((L j).layer μ).level.R i x)
    (hj : j < r.k) (ht : t ∈ Set.Icc (0:ℝ) 1) (hN : 1 ≤ N)
    (hk : (L j).K = b.K) (he : (L j).t = r.t (j+1))
    (hl : Real.exp (-6*N) ≤ τ)
    (hr : ∀ ω, ∃ d : Run L ω r.k (Real.exp (2*β*N)) q.δ q.setup.potential,
      q.setup.potential / d.τ ≤ Real.exp (6*N))
    (ha : ∃ f : ActiveRadius v N, f.w^2 = r.t (j+1) ∧
      f.p = min 1 (deviation i x τ (r.t (j+1)))) :
    q.setup.loss.Local σ v N (r.t (j+1))
      (traceMean μ (((L j).layer μ).level.Y N))
      D t := by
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
      ((r.t (j+1))^2 * Real.exp (-5*N)) := h.average
  let e' : Regions (r.tiles j).n (L j).t :=
    ⟨e.E,e.M,e.B,e.pos,e.measurable,e.overlap,by rw [he]; exact e.number⟩
  have hc' : e'.price q.δ (q.A N (r.t (j+1))) ≤ q.setup.loss.factor N*(L j).t⁻¹ :=
    hc.trans_eq (by rw [he])
  obtain ⟨f,hf,hf'⟩ := ha
  apply (congrArg (fun u => q.setup.loss.Local σ v N u
    (traceMean μ (((L j).layer μ).level.Y N))
    D t) he).mp
  have hs' : σ⁻¹^2*((r.t (j+1))^2*Real.exp (-5*N)) ≤
      (r.t (j+1))^2*Real.exp (-N) := by
    refine (mul_le_mul_of_nonneg_right hσ' (by positivity)).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add,show 4*N + -5*N = -N by ring]
  refine scalar_compared μ (L j) b _ _ hσ hd ht q.setup.loss hk e' hc' ha' (by positivity)
    ((Finset.sum_le_sum (fun _ _ => hs')).trans (total_fee hp (count_small hp hnum))) hh ⟨f,hf.trans he.symm,hf'⟩ hs ?_
  intro m ω
  exact overlap (hr ω).choose j hj m hN ((hl.trans (r.first _ hj)).trans_eq he.symm)
    (hr ω).choose_spec e' ha'


end Critical.Seed
