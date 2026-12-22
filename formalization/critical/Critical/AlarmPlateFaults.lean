import Critical.AlarmPlateQuiet

/-! Each threshold is fixed before the limit and tested on the true
auxiliary Gaussian field. One countable exception family suffices for
all fixed backward indices and arbitrarily small thresholds. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


open ProbabilityTheory
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

private theorem offset_window (b : Visit (law P : Measure (Space Ω)) scope)
    (hr : b.p.Origin W φ L B) (i : ℕ) :
    Real.exp (-3*b.p.N) ≤ b.cellRadius i ∧ b.cellRadius i ≤ Real.exp (-β*b.p.N) := by
  have he : b.p.τ = micro L B b.p.i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hr
    rw [h]; rfl
  have hs := hr.start
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq, ← Real.exp_add, show -3*b.p.N + -3*b.p.N = -6*b.p.N by ring]
    exact (micro_bottom hs.hl hs.hb hs.bottom hs.high).trans
      (he.ge.trans (b.p.r.first _ (b.prev_valid i)))
  · refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq, ← Real.exp_add, show -β*b.p.N + -β*b.p.N = -2*β*b.p.N by ring]
    exact b.p.r.last _ (b.prev_valid i)

private theorem offset_probability (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Visit (law P : Measure (Space Ω)) scope) (i : ℕ) (a : ℝ) :
    (law P : Measure (Space Ω)).real {ω | a < ‖b.offsetField W ω i‖} =
      (product P : Measure (ℕ → Ω)).real
        {ω | a < ‖aux m.d.φ W (b.prev i) ⌊b.p.i.length⌋₊ (b.cellRadius i) ω‖} := by
  have h : MeasurePreserving Prod.fst (law P : Measure (Space Ω))
      (product P : Measure (ℕ → Ω)) := by
    refine ⟨measurable_fst,?_⟩
    change ((product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact h.measureReal_preimage (measurableSet_lt measurable_const
    (aux_measurable m.d.φ W (b.prev i) ⌊b.p.i.length⌋₊ (b.cellRadius i)).norm).nullMeasurableSet

theorem quiet_faults (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) {M : ℝ} (a : Faults v M) :
    ∃ b : Faults v M, ∀ (ρ : ℕ → ℕ) (ω : ℕ → Space Ω),
      (∀ j, ∀ᶠ n in atTop, ω n ∉ b.bad j (ρ n)) →
      (∀ j, ∀ᶠ n in atTop, ω n ∉ a.bad j (ρ n)) ∧ Quiet W (v ∘ ρ) ω := by
  have hn : Tendsto (fun n => (v n).p.N) atTop atTop :=
    tendsto_atTop_mono (fun n => (show length v n/2 ≤ (v n).p.N by
      change (v n).p.i.length/2 ≤ _
      linarith only [(hr n).high])) (hl.atTop_div_const (by norm_num : (0:ℝ) < 2))
  let S (p : ℕ × ℕ) (n : ℕ) := {ω | 1/((p.2:ℝ)+1) < ‖(v n).offsetField W ω p.1‖}
  let μ : Measure (Space Ω) := law P
  have hs (p : ℕ × ℕ) : ∃ K > rate M, ∀ᶠ n in atTop,
      μ (S p n) ≤ ENNReal.ofReal (Real.exp (-K*length v n)) := by
    let K := |rate M|+1
    have hK : 0 ≤ K := by unfold K; positivity
    refine ⟨K, (le_abs_self _).trans_lt (lt_add_one _), ?_⟩
    filter_upwards [hn.eventually (aux_tail m.d.φ W q.setup.beta
      (by positivity : 0 < 1/((p.2:ℝ)+1)) (2*K))] with n hh
    have h := (hr n).start
    obtain ⟨hu,hw⟩ := offset_window (v n) (hr n) p.1
    rw [← ofReal_measureReal (μ:=μ) (s:=S p n) (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    unfold μ S
    rw [offset_probability]
    refine (hh _ h.low h.high ((v n).prev p.1) _ hu hw).trans (Real.exp_le_exp.mpr ?_)
    change _ ≤ -K*(v n).p.i.length
    linarith only [mul_le_mul_of_nonneg_left h.high hK]
  obtain ⟨b,hb⟩ := combined a ⟨fun j => S (Nat.unpair j),fun j => hs (Nat.unpair j)⟩
  refine ⟨b,?_⟩
  intro ρ ω h
  obtain ⟨hx,hy⟩ := hb ρ ω h
  refine ⟨hx,fun i => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  have hj : ∀ᶠ n in atTop, ω n ∉ S (i,k) (ρ n) := by
    have hu : ∀ᶠ n in atTop, ω n ∉ S (Nat.unpair (Nat.pair i k)) (ρ n) := hy (Nat.pair i k)
    simpa only [Nat.unpair_pair] using hu
  filter_upwards [hj] with n ha
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (le_of_not_gt ha).trans_lt hk

end Critical.Shield.Alarm
