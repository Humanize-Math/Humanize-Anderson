import Critical.SpatialTotalGiven
import Critical.AnnulusFreeGradientLayout
import Critical.AnnulusFreeGradientStable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGradientDenseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance freeGradientDenseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGradientDenseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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



theorem gradient_interior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        (_v : Gauge W φ m B (-w.1)) {k : ℕ}, k ≤ s.grid.k → A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
        s.grid.logPoint k < -β*(-w.1) → Trajectory.Body.Safe β J (-w.1) w.2.1 →
        h.AgreesAt k →
        Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
        ∃ (b : ℝ) (E : Set (ℕ → Ω)), 1 ≤ b ∧ max (k:ℝ) (Real.exp (γ*A)) ≤ b ∧
          MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-(6*ζ₀.val)*A) ∧
          ∀ z ∉ E, ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C := by
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) hf hb hT).and
    (all_inward W φ m 2 (by norm_num) hf hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel J
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨κ,hκ,hp'⟩ := he.stopped_tests (by norm_num) hb hf hα hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨M,hd⟩ := eventually_atTop.mp (hJ.and hp')
  obtain ⟨C,γ₀,hC,hγ₀,ha⟩ := gradient_layout (J:=J) W φ m hf.profiles hb hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost
  refine ⟨C,γ₀,hC,hγ₀,?_⟩
  filter_upwards [ha hγ₀ le_rfl,eventually_ge_atTop M] with A hact ha'
  intro s w h v k hk hl he hw hx hy hr
  obtain ⟨hi,hp⟩ := hd _ (ha'.trans hl)
  have hlen := v.at_length w.2.1
  have hv := v.valid hx
  have hh := (s.through v w.2.1 hl he hw).mp hr
  obtain ⟨hk',hv'⟩ := aligned_endpoint v hl he hk hw
  obtain ⟨h₁,_⟩ := hp hlen hv (hi _ hlen hv) hh hk' hv'.le
  exact hact h v hk hl he hw hx (h.agreed_test v hk hl he hw hy h₁)

theorem gradient_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
        {k : ℕ}, k ≤ s.grid.k → w ∈ Plate β J A → s.grid.logPoint k ≤ -A/100 →
        (∀ {u} (d : s.Room u), d.AgreesAt k) →
        Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
        ∃ (b : ℝ) (E : Set (ℕ → Ω)), 1 ≤ b ∧ max (k:ℝ) (Real.exp (γ*A)) ≤ b ∧
          MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-(6*ζ₀.val)*A) ∧
          ∀ z ∉ E, ThinPrefix s.grid (fun i => hw.self_of_nhds.frozenMask i z) k (b+2) C := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (gradient_interior W φ m hb hf hc hT hh hδ hu),eventually_gt_atTop 0]
    with R hr hr'
  filter_upwards [ht.eventually hr,eventually_gt_atTop 0] with J hJ hJ'
  obtain ⟨M,hd⟩ := eventually_atTop.mp hg
  obtain ⟨C,γ,hC,hγ,he⟩ := hJ
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [he,Gauge.account W φ m B,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop M]
    with A ha hm hl hn s w hw k hk hP hy hy' hf'
  refine hw.self_of_nhds.thin_reach (hm s) _ hk (by positivity) ?_
  refine (dense_modes hw hJ' hl hr' hP hf').mono ?_
  rintro u ⟨d,h₁,h₂,h₃,h₄⟩
  obtain ⟨v⟩ := hd _ (hn.trans h₁)
  have ht' : s.grid.logPoint k < -β*(-u.1) := by
    have hh : -u.1 ≤ A+1 := by
      have h := Nat.lt_floor_add_one (-u.1)
      rw [h₂] at h
      exact h.le.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)
    linarith only [mul_le_mul_of_nonneg_left hh q.beta.le,hy,
      mul_le_mul_of_nonneg_right hu s.pos.le,hu,s.large]
  obtain ⟨b,E,hb,hb',_,hp',he'⟩ := ha d v hk h₁ h₂ ht' h₃ (hy' d) h₄
  exact ⟨d,b,E,hb,hb',hp',he'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
