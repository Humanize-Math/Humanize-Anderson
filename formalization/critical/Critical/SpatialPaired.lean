import Critical.SpatialQuiet

/-! The estimates for all cells on the common quiet event suffice for
the paired short tests. Only the three anchored integral bounds remain. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {D ξ α : ℝ} {e : Record.Band φ (Seed.copy W₀ 0) N D ξ α}
  {Y : ℕ → Contact (Space Ω) β}
  {v₁ : ShortAt e w} {v₂ : ShortAt e (N^(1/50:ℝ)*w)}

variable {J K₀ : ℝ}

private def enlarge {X Y : Type*} [MeasurableSpace X] {m : Measure X}
    {F U : X → ℝ} {proj : X → Y} {a b : ℝ} (h : ShortTest.Anchor m F U a proj) (hab : a ≤ b) :
    ShortTest.Anchor m F U b proj where
  weight := h.weight
  nonneg := h.nonneg
  multiplier := h.multiplier
  positive := h.positive
  localized := h.localized
  integrable := h.integrable
  mass := h.mass.trans hab


def anchors_up (hw : 0 < w) (h₁ : w ≤ 1) (p : Record.Box) (hk : K₀ ≤ K)
    (u : v₁.Anchors hw h₁ p (Method.supply P) K₀ ρ) :
    v₁.Anchors hw h₁ p (Method.supply P) K ρ := by
  have hn := e.param.hn
  have he : ShortTest.price N K₀ ≤ ShortTest.price N K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (sq_nonneg _)
  exact ⟨u.a,u.leading,enlarge u.central he,enlarge u.fourth he,enlarge u.mixed he⟩

theorem batch_small (q : Plan β) {m : Method q.setup} :
    ∀ᶠ N : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.N = N → N ≤ a.i.length →
      ((a.r.k:ℝ)+1)*Real.exp (-8*a.i.length) ≤ (N⁻¹)^13 := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((14:ℕ):ℝ) 8 (by norm_num)).const_mul
    (q.setup.loss.K+1)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)]
    with N he hn
  intro a ha hl
  have hc : (a.r.k:ℝ) ≤ q.setup.loss.K*N := by simpa only [ha] using a.r.count
  have hp := zero_lt_one.trans_le hn
  have hr := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (by norm_num : (-8:ℝ) ≤ 0))
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
  have he' : (q.setup.loss.K+1)*(N^14*Real.exp (-8*N)) < 1 := by
    simpa only [Real.rpow_natCast] using he
  refine le_trans ?_ he'.le
  have h₀ : (a.r.k:ℝ)+1 ≤ (q.setup.loss.K+1)*N := by linarith only [hc,hn]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)
    (by positivity)).trans_eq (by ring)

theorem ScarceAt.paired (h : ScarceAt W₀ φ m L B J A) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {a : Course (Space Ω) m} {D ξ α : ℝ} {e : Record.Band φ (Seed.copy W₀ 0) N D ξ α},
      Method.AdmissibleRecord W₀ φ q m L B J a → Covered a P A → Linked a e →
      ∀ {w : ℝ} (v₁ : ShortAt e w) (v₂ : ShortAt e (N^(1/50:ℝ)*w)),
      Ladder a.r v₂.m w → a.τ ≤ w^2 → Real.exp (-N) ≤ w →
      ∀ (hw : 0 < w) (h₁ : w ≤ 1) (p : Record.Box) {K₀ ρ K : ℝ},
      K₀ ≤ K → K₁ ≤ K → Nonempty (v₁.Anchors hw h₁ p (Method.supply P) K₀ ρ) →
        Nonempty (v₁.PairedTests v₂ hw h₁ p K ρ) := by
  obtain ⟨κ,K',_,_,hh⟩ := (h.cells (by norm_num : (0:ℝ) < 1/8)).batches
  obtain ⟨T,hT⟩ := eventually_atTop.1 hh
  obtain ⟨K₁,h₁,hb⟩ := chain_blocks (m := m) (W₀ := W₀) (φ := φ) (L := L+1) (B := B) q K'
  refine ⟨K₁,h₁,?_⟩
  filter_upwards [hb,batch_small (Ω := Ω) (m := m) q,eventually_ge_atTop T]
    with N hb hN ht
  intro a D ξ α e ha hc hlink w v₁ v₂ hℓ hm hw hw₁ hw₂ p K₀ ρ K hK₀ hK₁ hu
  obtain ⟨u⟩ := hu
  have hn := hlink.length
  subst N
  have hl := (record_schedule ha).1.left
  obtain ⟨Y,E,hE,hp,hy⟩ := hT _ (ht.trans hl) rfl ha hc hℓ hm hw
  refine ⟨⟨anchors_up hw₁ hw₂ p hK₀ u,E,hE,hp.trans (hN rfl hl),?_⟩⟩
  filter_upwards with z
  intro hq hz
  have ho := hy z hz
  obtain ⟨b⟩ := hb rfl ha.origin (hlink.clear hq) ho p
  change Nonempty (Block (probe hw₁ a.N p) (ShortLift.R w (PositiveEnd.inverse e z))
    (ShortLift.R w (v₂.G z)) a.N K)
  rw [hlink.finish v₁.evolution ho,hlink.mate rfl ho]
  exact ⟨{b with budget := b.budget.trans hK₁}⟩

end Critical.Shield.Spatial
