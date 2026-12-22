import Critical.SpatialTotalGiven
import Critical.TangentSlotSlopeFrame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSlopePlacedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance slotSlopePlacedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSlopePlacedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}



variable (h) {k n : ℕ} {F ε : ℝ}
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem soft_merge_prefix (hk : k ≤ s.grid.k) (ha : 2 ≤ A) (hl : A ≤ -w.1)
    (hγ : 0 < γ) (he : 0 < ε)
    (hs : h.ActivePrefix z k n (Real.exp (2*γ*(-w.1))^2) (Real.exp (-(2*γ)*A)))
    (hs' : h.ActivePrefix z k n (Real.exp (γ*(-w.1))^2) (Real.exp (-γ*A)))
    (hp : ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le hk) z (-w.1)
      (Real.exp ((-w.1)^(ε/2))) F) :
    h.PrefixControlAt hk z n (Real.exp (2*γ*A)^2) (Real.exp (-γ*A)) (Real.exp (A^ε)) F := by
  have ht : -w.1 ≤ 2*A := by linarith only [h.hi,ha]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj x
    obtain ⟨t,h₁,h₂⟩ := hs.1 j hj x
    refine ⟨t,h₁,?_⟩
    intro i hi hu
    apply h₂ i hi
    refine hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _) _) (s.grid.pos _).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))
  · intro j hj i hi hu
    refine hs'.2 j hj i hi (lt_of_le_of_lt ?_ hu)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr ?_) _) (s.grid.pos _).le
    exact (mul_le_mul_of_nonneg_left ht hγ.le).trans_eq (by ring)
  · intro j hj
    exact (hp j hj).raise hl (power_compare ha (s.pos.le.trans hl) ht he)

theorem soft_interior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) {b : ℝ} (hb' : 0 < b)
    (K : ℝ) (hθ : 0 ≤ θ) :
    let L := (4*(θ+56)+4)/(frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb' K).choose_spec.choose
    ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B → Room.SoftChain ζ₀ W φ m B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∃ (n : ℕ) (γ U : ℝ), 0 < γ ∧ γ ≤ η ∧ ∀ᶠ A in atTop,
          ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
          (∀ j, ∀ hj : j < s.grid.k, h.ProbePanel hj U (Real.exp (-θ*A))) ∧
          ∀ (_v : Gauge W φ m B (-w.1)) {k : ℕ} (hk : k ≤ s.grid.k), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
          h.AgreesAt k →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ z ∉ E, h.PrefixControlAt hk z n (Real.exp (2*γ*A)^2) (Real.exp (-γ*A))
              (Real.exp (A^(η/2))) (Real.exp (-θ*A)) := by
  intro L m hm hp hf ζ₀ hc hsc hT hh hδ hu
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hso,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) hf hb hT).and
    (hsc.and (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT))).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  obtain ⟨e,he,_⟩ := hpeel J
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and hp')
  obtain ⟨U,hU,hu⟩ := given_probes W φ q B hb' K hθ hm hp hf
  obtain ⟨n,γ₀,hγ₀,ha⟩ := early_activity (J:=J) W φ m hf.profiles hb hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost
  let γ := min η (γ₀/2)
  have hg : 0 < γ := lt_min hη (half_pos hγ₀)
  have huu : 2*γ ≤ γ₀ := by linarith only [show γ ≤ γ₀/2 from min_le_right _ _]
  refine ⟨n,γ,U,hg,min_le_left _ _,?_⟩
  filter_upwards [hu,soft_prefix (hso J) (half_pos (half_pos hη)) hU,
    ha hg (by linarith only [hg,huu]),ha (show 0 < 2*γ by positivity) huu,
    eventually_ge_atTop M,eventually_ge_atTop (4:ℝ)] with A hu' hpan hact hact' ha' h₃
  intro s w h
  refine ⟨fun _ hj => hu' h hj,?_⟩
  intro v k hk hl he hw hx hy hr
  obtain ⟨hi,hp⟩ := hd _ (ha'.trans hl)
  have hlen := v.at_length w.2.1
  have hv := v.valid hx
  have hh := (s.through v w.2.1 hl he hw).mp hr
  obtain ⟨hk',hv'⟩ := aligned_endpoint v hl he hk hw
  obtain ⟨h₁,h₂⟩ := hp hlen hv (hi _ hlen hv) hh hk' hv'.le
  obtain ⟨E,hE,hp',ha'⟩ := hpan h hk (Real.exp_pos _).le hl (fun _ hj => hu' h hj)
    (fun j hj => h.agreed_at v hl he (hj.trans_le hk)
      ((s.grid.logPoint_mono hj).trans_lt hw) (hy j hj) (h₂ j hj))
  have hi := h.agreed_test v hk hl he hw hy h₁
  obtain ⟨F,hF,hv,hz⟩ := hact h v hk hl he hw hx hi
  obtain ⟨G,hG,hg',hz'⟩ := hact' h v hk hl he hw hx hi
  refine ⟨E ∪ (F ∪ G),hE.union (hF.union hG),
    (measureReal_union_le _ _).trans ((add_le_add hp'
      ((measureReal_union_le _ _).trans (add_le_add hv hg'))).trans ?_),?_⟩
  · have hh : 1+(2+2) ≤ Real.exp (ζ₀.val*A) := by
      linarith only [h₃,Real.add_one_le_exp (ζ₀.val*A),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    rw [← add_mul,← one_add_mul]
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro z hnot
  exact h.soft_merge_prefix hk (by linarith only [h₃]) hl hg (half_pos hη)
    (hz' z (fun he => hnot (.inr (.inr he)))) (hz z (fun he => hnot (.inr (.inl he))))
    (ha' z (fun he => hnot (.inl he)))

end Room
end Gauge
end Critical.Shield.Method.Vary



