import Critical.JointOffSchedule

/-! Simultaneous weak tests on polynomial grids. Each countable family
has its own uniform mesh and moment constants. The tolerated errors on
a selected path have no prescribed large deviation parameter. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Filter ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {l : ℕ → ℝ} {M H : ℝ} {β : ℝ} {s : Seed.Setup β} {m : Method s}
    {valid : Course Z m → Prop} {v : ℕ → Visit μ valid}

structure Payments (μ : Measure Z) (l : ℕ → ℝ) where
  N : ℕ → ℕ → ℕ
  tests : ∀ j n, Fin (N j n) → Z → ℝ
  η : ∀ j n, Fin (N j n) → ℝ
  C : ℕ → ℝ
  δ : ℕ → ℝ
  k : ℕ → ℕ
  p : ℕ → ℕ
  pos : ∀ j, 0 < C j
  step : ∀ j, 0 < δ j
  grid : ∀ j, ∀ᶠ n in atTop, (N j n : ℝ) ≤ C j * l n ^ p j
  cells : ∀ j, ∀ᶠ n in atTop, ∀ i, η j n i ≤ 1 ∧
    Nonempty (Schedule μ (l n) (η j n i) (C j) (δ j) (k j) (tests j n i))

namespace Payments

variable (b : Payments μ l)

def bad (j : ℕ) (D : ℝ) (n : ℕ) :=
  ⋃ i, {z | D * envelope (l n) (b.η j n i) (b.k j) < |b.tests j n i z|}

def Paid (ρ : ℕ → ℕ) (ω : ℕ → Z) : Prop :=
  ∀ j, ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ i,
    |b.tests j (ρ n) i (ω n)| ≤ D * envelope (l (ρ n)) (b.η j (ρ n) i) (b.k j)

theorem charge (hl : Tendsto l atTop atTop) {J : ℝ} (hj : 0 ≤ J) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, μ.real (b.bad j D n) ≤ Real.exp (-J*l n) := by
  obtain ⟨D,hD,h⟩ := Schedule.rates μ (b.pos j) (b.step j) hj (b.k j)
  refine ⟨D,hD,?_⟩
  filter_upwards [b.grid j,b.cells j,hl.eventually h,hl.eventually (poly_budget (b.C j) (b.p j))]
    with n hg hc ht hp
  have hh (i : Fin (b.N j n)) := ht (hc i).1 (hc i).2.some
  unfold bad
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun i _ => hh i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hg.trans hp) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem faults (b : Payments μ (length v)) (M H : ℝ) (hl : Tendsto (length v) atTop atTop) :
    ∃ a : Faults v M, (∀ k, Cheap μ (length v) H (a.bad k)) ∧
      ∀ ρ ω, (∀ k, ∀ᶠ n in atTop, ω n ∉ a.bad k (ρ n)) → b.Paid ρ ω := by
  let J := |rate M| + |H| + 1
  have h₁ : rate M < J := by unfold J; linarith [le_abs_self (rate M),abs_nonneg H]
  have h₂ : H < J := by unfold J; linarith [le_abs_self H,abs_nonneg (rate M)]
  choose D hD hr using b.charge hl (by unfold J; positivity : 0 ≤ J)
  refine ⟨⟨fun k => b.bad k (D k),?_⟩,fun k => ⟨J,h₂,hr k⟩,?_⟩
  · intro k
    refine ⟨J,h₁,?_⟩
    filter_upwards [hr k] with n hn
    rw [← ofReal_measureReal (μ := μ) (s := b.bad k (D k) n) (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hn
  · intro ρ ω h k
    refine ⟨D k,hD k,?_⟩
    filter_upwards [h k] with n hn
    exact fun i => le_of_not_gt fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)

omit [IsProbabilityMeasure μ] in
theorem Paid.sub {b : Payments μ l} {ρ : ℕ → ℕ} {ω : ℕ → Z}
    (h : b.Paid ρ ω) {ι : ℕ → ℕ} (hι : StrictMono ι) : b.Paid (ρ ∘ ι) (ω ∘ ι) := by
  intro j
  obtain ⟨D,hD,hh⟩ := h j
  exact ⟨D,hD,hι.tendsto_atTop.eventually hh⟩

omit [IsProbabilityMeasure μ] in
theorem Paid.limit {b : Payments μ l} {ρ : ℕ → ℕ} {ω : ℕ → Z}
    (h : b.Paid ρ ω) (hl : Tendsto l atTop atTop) (hr : StrictMono ρ) (j : ℕ)
    (i : ∀ n, Fin (b.N j (ρ n))) (he : Tendsto (fun n => b.η j (ρ n) (i n)) atTop (𝓝[>] (0:ℝ))) :
    Tendsto (fun n => b.tests j (ρ n) (i n) (ω n)) atTop (𝓝 0) := by
  obtain ⟨D,_,hh⟩ := h j
  have ht := (envelope_limit (hl.comp hr.tendsto_atTop) he (b.k j)).const_mul D
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hh] with n hn
  rw [Real.norm_eq_abs]
  exact hn (i n)

end Payments
end Critical.Shield.Alarm.OffBall
