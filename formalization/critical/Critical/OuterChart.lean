import Critical.StayChart

/-!
# Attaching uniform outer estimates to the chart

The path only records a numerical separation from the physical mass
box at its outer contacts. One uniform estimate over the clock corridor
provides the corrector bounds, both at the original cutoff and at every
recorded upper endpoint of the path.
-/
noncomputable section
namespace Critical.Trajectory
open PAM4D FixedMass MeasureTheory Filter Topology FirstContact Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
universe v

namespace FirstContact.Outer.Setup
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : Setup Ω} {f : UnitTorusL2} {b : Probe f} {J K₀ K : ℝ}

private theorem widen {B C : ℝ} {Y : Ω → UnitTorusL2}
    (h : Moment μ B Y) (hle : B ≤ C) : Moment μ C Y :=
  ⟨h.mem,h.bound.trans hle⟩

theorem Estimates.mono (h : a.Estimates b μ J K₀) (hk : K₀ ≤ K) :
    a.Estimates b μ J K := by
  have he : a.costE K₀ ≤ a.costE K :=
    mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg a.positive.le _)
  have hd : a.costD K₀ ≤ a.costD K :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg a.positive.le _)) (by positivity)
  exact ⟨h.cost.trans hk,h.contraction_integrable,h.contraction_bound,
    widen h.linear he,widen h.quadratic he,widen h.free hd,widen h.comm₁ hd,
    widen h.comm₂ hd,widen h.smooth₁ hd,widen h.smooth₂ hd,widen h.cubic hd,
    widen h.quartic hd,widen h.product hd⟩

end FirstContact.Outer.Setup

namespace Chart

variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)
  (T : UnitTorusL2 → (Ω → UnitTorusOperator) → ℝ → ℝ → ℝ → Prop)

/-- The constants are uniform in the matrix, the cutoff in the corridor,
and the choice of continuous representative of the probe. -/
def OuterBounds (J : ℝ) : Prop :=
  ∀ f : UnitTorusL2, RealProbe f → ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ᶠ N in atTop, ∀ i, Record.Corridor N i →
      ∀ G (hG : matrixCube G (1/8)) (b : Outer.Probe f),
        (⟨i,G,hG,φ.sample W i.ε⟩ : Outer.Setup Ω).Estimates b (P : Measure Ω) J K₀

/-- At the outer boundary the chart supplies just the threshold on the
physical mass. The other alternative is the unchanged interior condition. -/
def RawContacts (J : ℝ) : Prop :=
  ∀ f : UnitTorusL2, RealProbe f → ∀ K₀ : ℝ, 0 < K₀ →
    ∃ C K δ : ℝ, K₀ ≤ K ∧ 0 < C ∧ 0 < δ ∧
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
    (q.plan i).Safe (q.plan i).base → ∀ a,
      let d := q.model φ W
      let c := parameter d i a
      (¬ Alive d i a i.last → (J+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1|) ∧
      ∀ l, j ≤ l → l < i.last → Alive d i a (l+1) →
        ¬ Through d φ W C i a l →
        if l+1 = i.last then
          (J+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1| ∨
            T f (inverse φ W i c) (coupling i.strength i.ε) K δ
        else
          let p := q.point (l+1) (q.record i c (l+1))
          (J+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| ∨ T f (RecordContour.original p φ W) p.g K δ

variable {q φ W u T}

theorem RawContacts.contacts {J : ℝ} (h : q.RawContacts φ W u T J) (hJ : 0 ≤ J)
    (hb : OuterBounds φ W J) :
    q.Contacts φ W u T := by
  intro f hf
  obtain ⟨K₀,hK₀,hb⟩ := hb f hf
  obtain ⟨C,K,δ,hK,hC,hδ,hj⟩ := h f hf K₀ hK₀
  refine ⟨C,K,J,δ,hC,hK₀.trans_le hK,hJ,hδ,?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (scale_tendsto.eventually hb)
  filter_upwards [hj,eventually_ge_atTop m] with j hj' hmj
  filter_upwards [hj',Outer.terminal_corridor (u := u),
    (Cutoff.length_tendsto (u := u)).eventually hb] with i hi hc hi'
  intro hs a
  let d := q.model φ W
  let c := parameter d i a
  have start (hgap : (J+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1|) :
      OuterStart φ W i c f J K := by
    refine ⟨hgap,fun b => ?_⟩
    exact (hi' i hc _ (Outer.scalar φ W i).cube b).mono hK
  obtain ⟨hstart,hstep⟩ := hi hs a
  refine ⟨fun hfail => start (hstart hfail),?_⟩
  intro l hjl hl ha hfail
  have hr := hstep l hjl hl ha hfail
  by_cases hk : l+1 = i.last
  · rw [if_pos hk] at hr ⊢
    exact hr.elim (fun hgap => Or.inl (start hgap)) Or.inr
  · rw [if_neg hk] at hr ⊢
    let p := q.point (l+1) (q.record i c (l+1))
    rcases hr with hgap | hint
    · refine Or.inl ⟨hgap,fun b => ?_⟩
      have hh := hm (l+1) (hmj.trans (hjl.trans (Nat.le_succ l)))
      exact (hh p.i p.size _ (Outer.record φ W p).cube b).mono hK
    · exact Or.inr hint

end Chart
end Critical.Trajectory
