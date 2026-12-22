import Critical.TransitBorderNoise

noncomputable section
namespace Critical.Shield.Method.Vary.Border
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Critical.Collar
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderFailuresInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 740000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i ι : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B ι))
  (c : ℝ) (hn : 0 < n)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {G : KineticMatrix} (hG : matrixCube G (1/8))


variable {d : Kinetic} {a : RealAxis.HeatSymbol}
local instance borderReadSpace {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    (p : Parametrization ρ) : MeasurableSpace p.X := p.space

private theorem bareLoss_law :
    (supply P).real (m.data W φ i r j ⁻¹' ((fun u => u 0) ⁻¹' bareLoss i B)) =
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) := by
  have he := (m.entry_law_zero W φ i r).trans (Resampling.field_law φ W i).symm
  have hh := congrArg (fun μ : Measure FieldSample => μ.real (bareLoss i B)) he
  simp only [Measure.real,Measure.map_apply (m.entry_measurable W φ i r 0)
    (bareLoss_measurable i B),Measure.map_apply (Resampling.field_measurable φ W i)
      (bareLoss_measurable i B)] at hh
  exact hh

private theorem combine {x y N : ℝ} (hN : 1 ≤ N) (hx : x ≤ Real.exp (-(y+1)*N)) :
    x + Real.exp (-(y+1)*N) ≤ Real.exp (-y*N) := by
  calc
    _ ≤ 2*Real.exp (-(y+1)*N) := by linarith only [hx]
    _ ≤ Real.exp N*Real.exp (-(y+1)*N) := mul_le_mul_of_nonneg_right
      (by linarith only [hN,Real.add_one_le_exp N]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show N + -(y+1)*N = -y*N by ring]


theorem enough (L B : ℝ) :
    ∀ᶠ N in atTop, ∀ i ι : Cutoff, N = (⌊ι.length⌋₊:ℝ)+1 →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-180*N) →
      ∀ (hn : 0 < (⌊ι.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B ι)) (j : ℕ), j < r.k →
      Facts m φ N i ι ⌊ι.length⌋₊ L B →
      ∀ (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
        (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ),
      m.MarginSites W φ i r B c d a hn j E A δ →
      m.GoodSites W φ i r B c d a hn j E A δ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),noise W φ m L B]
    with N hN h i ι hM hc hn r j hj hg c d a E A δ h₀ p₀ hp t
  obtain ⟨p,hh,hL,hb',hs⟩ := h₀ p₀ hp t
  let e := m.rejected W φ i r B j p
  have hem : MeasurableSet e := m.rejected_measurable W φ i r B j p
  let q := {p with bad := p.bad ∪ e, exception := p.exception.union hem}
  refine ⟨q,⟨hh,hL,?_⟩,?_⟩
  · haveI := p.probability
    have he : p.ν.real e ≤ Real.exp (-101*N) := by
      unfold e
      rw [m.read_failures W φ i r B j p hp,failures,Set.preimage_union]
      refine (measureReal_union_le _ _).trans ((add_le_add
        ((bareLoss_law W φ i ι m r j).trans_le hc) (h i ι hM r j hj hg)).trans ?_)
      have h' := combine (x := Real.exp (-((179:ℝ)+1)*N)) (y := 179) hN le_rfl
      rw [show (179:ℝ)+1 = 180 by norm_num] at h'
      exact h'.trans
        (Real.exp_le_exp.mpr (by linarith only [hN]))
    refine (measureReal_union_le p.bad e).trans ((add_le_add hb' he).trans ?_)
    simpa only [show (100:ℝ)+1 = 101 by norm_num] using
      (combine (x := Real.exp (-((100:ℝ)+1)*N)) (y := 100) hN le_rfl)
  · refine hs.mono fun z hz hz' => ?_
    obtain ⟨h₁,h₂⟩ := margins i r B j (n := (⌊ι.length⌋₊:ℝ)) (u := (p.read z).2.1)
      (fun he => hz' (Or.inr he))
    exact hz (fun h => hz' (Or.inl h)) h₁ h₂


end Critical.Shield.Method.Vary.Border
