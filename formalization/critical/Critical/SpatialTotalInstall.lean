import Critical.SpatialTotalMatch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalInstallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialTotalInstallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialTotalInstallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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



theorem actual_both (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) {b : ℝ} (hb' : 0 < b)
    (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → historyExponent m + 22 ≤ θ →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
          (_v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
          s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
          h.AgreesAt k →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ (hp : RateProbes s K) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → h.frozenGood k z → h.SensorBound π k (Real.exp (η*A)) z hp ∧
              h.EnergyBound π k (Real.exp (η*A)) z := by
  obtain ⟨L,hL⟩ := probe_panels W φ q B hb' K hθ
  refine ⟨L,?_⟩
  intro m hm ht hp hf ζ₀ hc hT hh hδ hu
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) hf hb hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro η hη
  obtain ⟨e,he,_⟩ := hpeel J
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hs := Spatial.Deep.scarcity he (by norm_num) hb hf hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and hp')
  obtain ⟨U,hU,hu⟩ := hL hm hp hf
  obtain ⟨n,γ₀,hγ₀,ha⟩ := early_activity (J:=J) W φ m hf.profiles hb hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost
  let γ := min η γ₀
  have hg : 0 < γ := lt_min hη hγ₀
  filter_upwards [hu,total_prefix hs (saving_pos hg n) hU,ha hg (min_le_right _ _),
    sensors (W:=W) (B:=B) φ m K hg ht n,ledger_at (W:=W) (B:=B) φ m K hg ht n,
    eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with A hu' hpan hact hsen hleg ha' h₃
  intro s w h v k hk hl he hw hx hy hr
  obtain ⟨hi,hp⟩ := hd _ (ha'.trans hl)
  have hlen := v.at_length w.2.1
  have hv := v.valid hx
  have hh := (s.through v w.2.1 hl he hw).mp hr
  obtain ⟨hk',hv'⟩ := aligned_endpoint v hl he hk hw
  obtain ⟨h₁,h₂⟩ := hp hlen hv (hi _ hlen hv) hh hk' hv'.le
  obtain ⟨E,hE,hp',ha'⟩ := hpan h hk (Real.exp_pos _).le hl (fun _ hj => hu' h hj)
    (fun j hj => h.agreed_at v hl he (hj.trans_le hk)
      ((s.grid.logPoint_mono hj).trans_lt hw) (hy j hj) (h₂ j hj))
  obtain ⟨F,hF,hv,hz⟩ := hact h v hk hl he hw hx (h.agreed_test v hk hl he hw hy h₁)
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans ((add_le_add hp' hv).trans ?_),?_⟩
  · have hh : 1+2 ≤ Real.exp (ζ₀.val*A) := by
      linarith only [h₃,Real.add_one_le_exp (ζ₀.val*A),mul_le_mul_of_nonneg_right ζ₀.property s.pos.le]
    rw [← one_add_mul]
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  intro hpp H _ _ π hπ
  have hq : 1 ≤ Real.exp (γ*(-w.1))^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hg.le h.pos.le))
  filter_upwards [hsen h hl hk hpp hq π hπ,hleg h hl hk hpp hq π hπ] with z h₁ h₂
  intro han hs
  have hE' := ha' z (fun he => han (.inl he))
  have hF' := hz z (fun he => han (.inr he))
  have hu' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left η γ₀) s.pos.le)
  refine ⟨fun j hj hj' x => (h₁ hs hF' hE' j hj hj' x).trans hu',?_⟩
  intro d hd
  obtain ⟨h₁,h₂,h₃⟩ := h₂ hs hF' hE' d hd
  exact ⟨h₁,fun i hi => (h₂ i hi).trans (mul_le_mul_of_nonneg_right hu' (s.grid.pos _).le),h₃⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

