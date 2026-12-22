import PaperAlignment.BlockQuiet
import Critical.SpatialTrials

/-! A common event for the whole family of cells, for each inverse power. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {β A J : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}

open Reset Method.MeanPath ShortTest ShortTest.ShortAt

theorem combined_small (q : Plan β) {m : Method q.setup} (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {a : Course (Space Ω) m}, a.N = N → N ≤ a.i.length →
      ((a.r.k:ℝ)+1)*Real.exp (-8*a.i.length) + Real.exp (-(β/2)*N) < (N⁻¹)^p := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p+1:ℕ):ℝ) 8
    (by norm_num)).const_mul (q.setup.loss.K+1)
  have he' := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p:ℝ) (β/2) (half_pos q.beta)
  rw [mul_zero] at hh
  have ht := hh.add he'
  rw [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)]
    with N he hn
  intro a ha hl
  have hc : (a.r.k:ℝ) ≤ q.setup.loss.K*N := by simpa only [ha] using a.r.count
  have hp := zero_lt_one.trans_le hn
  have hr := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (by norm_num : (-8:ℝ) ≤ 0))
  have h₀ : (a.r.k:ℝ)+1 ≤ (q.setup.loss.K+1)*N := by linarith only [hc,hn]
  have h₁ : (q.setup.loss.K+1)*(N^(p+1)*Real.exp (-8*N)) + N^p*Real.exp (-(β/2)*N) < 1 := by
    simpa only [Real.rpow_natCast] using he
  rw [inv_pow,← one_div,lt_div_iff₀ (by positivity)]
  have hs := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (a.r.k:ℝ)+1 by positivity)).trans
    (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)
  refine lt_of_le_of_lt ?_ h₁
  exact (mul_le_mul_of_nonneg_right (add_le_add hs (le_refl (Real.exp (-(β/2)*N))))
    (by positivity)).trans_eq (by rw [pow_succ]; ring)

theorem ScarceAt.paper_chain (h : ScarceAt W₀ φ m L B J A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {a : Course (Space Ω) m}, a.N = N →
      Method.AdmissibleRecord W₀ φ q m L B J a → Preceding a P A →
      ∀ {k : ℕ} {w : ℝ}, Ladder a.r k w → a.τ ≤ w^2 → Real.exp (-N) ≤ w →
      ∃ (Y : ℕ → Contact (Space Ω) β) (E : Set (Space Ω)),
        MeasurableSet E ∧ (Method.supply P).real E < (N⁻¹)^p ∧
        ∃ (κ K : ℝ) (z : Space Ω), Chain a z k w κ K Y ∧
          ∀ z ∉ E, Chain a z k w κ K Y ∧ PaperCells N w C ((Y (a.r.k-k)).G z) ((Y 0).G z) := by
  obtain ⟨κ,K,hk,hk',hy⟩ := h.closed
  obtain ⟨T,hT⟩ := eventually_atTop.1 hy
  refine ⟨blockFee q K,blockFee_nn q K,?_⟩
  intro p
  filter_upwards [combined_small (Ω := Ω) (m := m) q p,eventually_ge_atTop T,discard hk q,
    eventually_wide_budget hk q,PaperBlock.eventually_silent_cost q.setup]
    with N hN ht hh' hwide hcost
  intro a hn ha hc k w hℓ hm hw
  subst N
  have hl := (record_schedule ha).1.left
  obtain ⟨Y,E,hE,hp,hy⟩ := batch hℓ hm hw hk hk' hh'.1 hh'.2
    (hT _ (ht.trans hl) rfl ha hc)
  obtain ⟨F,hF,hf,hq⟩ := wide_clear_event ha.origin hc.trusted hℓ.large hcost
  have hp' : (Method.supply P).real (E ∪ F) < (a.N⁻¹)^p :=
    (measureReal_union_le E F).trans_lt ((add_le_add hp hf).trans_lt (hN rfl hl))
  have hs : ∃ z, z ∉ E ∪ F := by
    by_contra! h
    have hu : E ∪ F = Set.univ := Set.eq_univ_of_forall h
    rw [hu,measureReal_univ_eq_one] at hp'
    have h₀ : a.N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ.large
    exact (not_lt.mpr (pow_le_one₀ (by have := hℓ.large; positivity) h₀)) hp'
  obtain ⟨z,hz⟩ := hs
  refine ⟨Y,E ∪ F,hE.union hF,hp',κ,K,z,hy z (fun he => hz (Or.inl he)),?_⟩
  intro u hu
  have h := hy u (fun he => hu (Or.inl he))
  exact ⟨h,h.paper_cells ha.origin (hq u (fun hf => hu (Or.inr hf))) hwide⟩

theorem ScarceAt.paper_blocks (h : ScarceAt W₀ φ m L B J A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {a : Course (Space Ω) m} {D ξ α : ℝ} {e : Record.Band φ (Seed.copy W₀ 0) N D ξ α},
      Method.AdmissibleRecord W₀ φ q m L B J a → Preceding a P A → Linked a e →
      ∀ {w : ℝ} (_v₁ : ShortAt e w) (v₂ : ShortAt e (N^(1/50:ℝ)*w)),
      Ladder a.r v₂.m w → a.τ ≤ w^2 → Real.exp (-N) ≤ w →
      ∃ E : Set (Space Ω), MeasurableSet E ∧ (Method.supply P).real E < (N⁻¹)^p ∧
        ∀ z ∉ E, PaperCells N w C (PositiveEnd.inverse e z) (v₂.G z) := by
  obtain ⟨C,hC,hc⟩ := h.paper_chain
  refine ⟨C,hC,?_⟩
  intro p
  filter_upwards [hc p] with N hN
  intro a D ξ α e ha hpre hlink w v₁ v₂ hℓ hm hw
  obtain ⟨Y,E,hE,hp,κ,K,z,_,hb⟩ := hN hlink.length ha hpre hℓ hm hw
  refine ⟨E,hE,hp,?_⟩
  intro u hu
  obtain ⟨ho,hu'⟩ := hb u hu
  rw [hlink.finish v₁.evolution ho,hlink.mate (v₂ := v₂) rfl ho]
  exact hu'

end Critical.Shield.Spatial
