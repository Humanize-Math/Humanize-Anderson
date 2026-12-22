import Critical.TangentQuarticPlaced
import Critical.TangentQuarticLedger
import Critical.OriginFieldRamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticDualPlateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance quarticDualPlateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance quarticDualPlateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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




theorem dual_plate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) (h₀ : ℝ)
    {b : ℝ} (hb' : 0 < b) (K : ℝ) :
    let L := (4*(max 0 (sensor_exponent q h₀)+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb' K).choose_spec.choose
    ∀ {m : Method q.setup}, m.H = h₀ → L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B → Room.JointChain ζ₀ W φ m B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
          {k : ℕ}, k ≤ s.grid.k → w ∈ Plate β J A → s.grid.logPoint k ≤ -A/100 →
          (∀ {u} (d : s.Room u), d.AgreesAt k) →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
              (π : ℕ → H →L[ℝ] RealTorusL2), (∀ i, ‖π i‖ ≤ 1) →
            ∀ᵐ z ∂ν₀, z ∉ E → z ∈ hw.self_of_nhds.frozenSafe k →
              hw.self_of_nhds.EnergyBound π k (Real.exp (A^η)) z := by
  intro L m hh hm hp hf ζ₀ hc hsc hT hh' hδ hu hg
  subst h₀
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (dual_interior W φ q hb hb' K (le_max_left 0 (sensor_exponent q m.H)) hm hp hf hc hsc hT hh' hδ hu),eventually_gt_atTop 0]
    with R hr hr'
  filter_upwards [ht.eventually hr,eventually_gt_atTop 0] with J hJ hJ'
  intro η hη hη'
  obtain ⟨M,hd⟩ := eventually_atTop.mp hg
  obtain ⟨n,γ,U,hγ,_,he⟩ := hJ hη
  let θ := max 0 (sensor_exponent q m.H)
  have hc' : historyExponent m + 22 ≤ θ := (sensor_exponent_eq m).ge.trans (le_max_right _ _)
  filter_upwards [he,Gauge.account W φ m B,eventually_gt_atTop (64*(2*J)),eventually_ge_atTop M,
    Method.meshes hp q.setup, dual_ledger (W:=W) (B:=B) φ m K hη hη' hγ hc' n]
    with A ha hm hl hn hmesh hc₀ s w hw k hk hP hy hy' hf'
  let h := hw.self_of_nhds
  have he : ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
      ∀ z ∉ E, h.JointPrefix hk z n (Real.exp (2*γ*A)^2) (Real.exp (-γ*A))
        (Real.exp (A^(η/2))) (Real.exp (γ/4*A)) (Real.exp (-θ*A)) := by
    refine h.joint_prefix_reach (hm s) hk (fun j hj => (ha h).1 j (hj.trans_le hk))
      (Real.exp_pos _).le (sq_nonneg _) (Real.exp_pos _).le ?_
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
    obtain ⟨E,_,hp',he'⟩ := (ha d).2 v hk h₁ h₂ ht' h₃ (hy' d) h₄
    exact ⟨d,E,hp',he'⟩
  obtain ⟨E,hE,hp',ha'⟩ := he
  have hK : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb' y _)
      (hmesh s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨E,hE,hp',?_⟩
  intro H _ _ π hπ
  have hq : 1 ≤ Real.exp (2*γ*A)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) s.pos.le))
  filter_upwards [hc₀ h hP.1 hk hK hq π hπ] with z hz
  exact fun hv hx => hz (h.frozenSafe_good hx) (ha' z hv).active (ha' z hv).panels

end Room
end Gauge
end Critical.Shield.Method.Vary


