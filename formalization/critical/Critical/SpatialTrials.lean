import Critical.SpatialClosed

/-! From the half-clock survey on an entire admissible family it is
enough to use trust on the preceding arcs. Monotonicity transfers
the mass and height thresholds to the full clock. -/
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

variable {J J' A' K₀ : ℝ}

theorem mass_mono (h : Method.AdmissibleRecord W₀ φ q m L B J a) (hj : J ≤ J') :
    Method.AdmissibleRecord W₀ φ q m L B J' a := by
  obtain ⟨N,p,r,h,ht,hp,hd,hc,hx,hG,he⟩ := h
  exact ⟨N,p,r,h,ht,hp,hd,hc.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (sq_nonneg _)),hx,hG,he⟩

theorem ScarceAt.trials (h : ScarceAt W₀ φ m L B J' A')
    (hh : Method.SurveyBounds W₀ φ m (L+1) B (Method.Half.Domain W₀ φ m L B J A) H)
    (hj : J ≤ J') (ha' : A ≤ A') (hd : β ≤ 10*q.δ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ᶠ N : ℝ in atTop,
    ∀ {a : Course (Space Ω) m} {D ξ α : ℝ} {e : Record.Band φ (Seed.copy W₀ 0) N D ξ α},
      Method.Half.Domain W₀ φ m L B J A a → a.i.length = a.N → Linked a e →
      ∀ {w : ℝ} (v₁ : ShortAt e w) (v₂ : ShortAt e (N^(1/50:ℝ)*w)),
      Ladder a.r v₂.m w → a.τ ≤ w^2 → Real.exp (-N) ≤ w →
      ∀ (hw : 0 < w) (h₁ : w ≤ 1) (p : Record.Box) {K₀ ρ K : ℝ},
      K₀ ≤ K → K₁ ≤ K → Nonempty (v₁.Anchors hw h₁ p (Method.supply P) K₀ ρ) →
        Nonempty (v₁.PairedTests v₂ hw h₁ p K ρ) := by
  obtain ⟨κ,K',hk,hk',hy⟩ := h.closed
  obtain ⟨T,hT⟩ := hh.trust
  obtain ⟨K₁,h₁,hb⟩ := chain_blocks (m := m) (W₀ := W₀) (φ := φ) (L := L+1) (B := B) q K'
  refine ⟨K₁,h₁,?_⟩
  filter_upwards [hb,batch_small (Ω := Ω) (m := m) q,eventually_ge_atTop T,hy,discard hk q]
    with N hb hN ht hy hh'
  intro a D ξ α e hdom hl hlink w v₁ v₂ hℓ hm hw hw₁ hw₂ p K₀ ρ K hK₀ hK₁ hu
  obtain ⟨u⟩ := hu
  have hn := hlink.length
  subst N
  have ha := mass_mono (hdom.admissible hl hd) hj
  have hc : Preceding a P A' := by
    refine ⟨(Nat.zero_le v₂.m).trans_lt hℓ.level,hT a hdom (ht.trans_eq hl.symm),?_⟩
    intro i hi hs t hmem
    exact (hdom.1 i hi hs t hmem).trans_le
      (mul_le_mul_of_nonneg_right ha' a.i.variance_pos.le)
  obtain ⟨Y,E,hE,hp,hy⟩ := batch hℓ hm hw hk hk' hh'.1 hh'.2 (hy hl ha hc)
  refine ⟨⟨anchors_up hw₁ hw₂ p hK₀ u,E,hE,hp.trans (hN rfl hl.ge),?_⟩⟩
  filter_upwards with z
  intro hq hz
  have ho := hy z hz
  obtain ⟨b⟩ := hb rfl ha.origin (hlink.clear hq) ho p
  change Nonempty (Block (probe hw₁ a.N p) (ShortLift.R w (PositiveEnd.inverse e z))
    (ShortLift.R w (v₂.G z)) a.N K)
  rw [hlink.finish v₁.evolution ho,hlink.mate rfl ho]
  exact ⟨{b with budget := b.budget.trans hK₁}⟩

end Critical.Shield.Spatial
