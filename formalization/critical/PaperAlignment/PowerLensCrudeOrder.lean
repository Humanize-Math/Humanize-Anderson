import PaperAlignment.PowerLensCrudeProp
import PaperAlignment.PowerLensPrefixAll
import PaperAlignment.PowerLensWide
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensCrudeOrder : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem lens_bound_mono {V : Type*} [NormedAddCommGroup V] {F : (ℕ → Ω) → V} {p D E : ℝ}
    (h : BoundUpTo ν₀ p F D) (he : D ≤ E) : BoundUpTo ν₀ p F E := by
  refine ⟨h.1.trans he,fun r hr => ?_⟩
  obtain ⟨hm,hb⟩ := h.2 r hr
  exact ⟨hm,hb.trans (ENNReal.ofReal_le_ofReal he)⟩

def ShortTailOrders (d : Board s w N θ M) (X : TangentV) (p : ℝ) (H γ c : ℝ) : Prop :=
  ∀ {k} (hk : k ≤ Tangent.Radii.count N A θ) {j : ℕ} (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j), t ≤ -Critical.Budget.a*A →
    (∀ i < k, Tangent.Radii.radius N A θ i ≤ Real.exp t) →
    ∀ (x : PT) (u : ℝ), 16*A^2 ≤ u →
      (u*Real.exp t ≤ dist x.1 x.2 →
        BoundUpTo ν₀ (2*p) (d.shortRowEntry hσ hk X hj ht x) (Real.exp (c*A-γ*u)*H)) ∧
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[sourceInfo W j x.1 (u*Real.exp t)] Y ∧
        BoundUpTo ν₀ (2*p) (fun z => d.shortRowEntry hσ hk X hj ht x z - Y z)
          (Real.exp (c*A-γ*u)*H)

theorem lens_tail_orders (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m)
    {p : ℝ} (hp : 0 < p) :
    ∃ γ > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℝ, ∀ᶠ N in atTop, ∀ {A θ M C J : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      |M| ≤ M₀ → Regime C N θ → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
        d.ShortTailOrders hσ X p H γ c := by
  have hn := Nat.ceil_pos.mpr hp
  have hn' : 0 < 2 * ⌈p⌉₊ := by omega
  have hx : 2*p ≤ (↑(2*⌈p⌉₊):ℝ) := by
    push_cast;exact mul_le_mul_of_nonneg_left (Nat.le_ceil p) (by norm_num)
  obtain ⟨δ,hd,b,hb,hs⟩ := lens_crude_separation_global hσ uσ W φ m B family hn
  obtain ⟨ε,he,e,he',hl⟩ := lens_crude_locality_global hσ uσ W φ m B family hn
  obtain ⟨a,ha,hm⟩ := T_crude_short_bound hσ W φ m B family (uσ.trans (by norm_num)) hp
  let c := max b e
  let γ := min δ ε
  refine ⟨γ,lt_min hd he,c,hb.trans_le (le_max_left _ _),?_⟩
  intro M₀
  filter_upwards [hm,hs,hl M₀,eventually_ge_atTop (4:ℝ)] with N hm hs hl hn₀
  intro A θ M C J s w d hM g hw hv X H hf k hk j hj t ht ht' hi x u hu
  have ha₀ : A/2 ≤ -w.1 := by linarith only [hw.1,d.fit.low,hn₀]
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  by_cases hnz : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · have hb₀ := hm d ha₀ hv X (H:=0) (by rw [hnz,norm_zero,mul_zero]) hk hj ht x
    rw [mul_zero] at hb₀
    have hu' := lens_bound_mono hb₀ (by positivity : 0 ≤ Real.exp (c*A-γ*u)*H)
    refine ⟨fun _ => hu',fun _ => 0,measurable_const,?_⟩
    simpa only [sub_zero] using hu'
  have hji := d.crude_interior hj ht ht'
  have hscale := (balancing_norm s.pos.le hnz).trans hf
  have hu' : 0 ≤ u := by linarith only [hu,sq_nonneg A]
  have hex {C D : ℝ} (hC : C ≤ c) (hD : γ ≤ D) :
      Real.exp (C*A-D*u)*H ≤ Real.exp (c*A-γ*u)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_right hC s.pos.le) (mul_le_mul_of_nonneg_right hD hu'))) hH
  constructor
  · intro hfar
    have hh := (hs d ha₀ hv X hf hscale hk hji ht x u (by linarith only [hu,sq_nonneg A]) hfar).1
    have hsmall := hex (le_max_left b e) (min_le_left δ ε)
    exact ((hh.bound (d.shortRow_measured hσ hk X hj ht x)).mono hsmall).up_to hx
  obtain ⟨Y,hY,hy⟩ := hl d hM g hw hv X hf hscale hk hji ht hi x u hu
  have hsmall := hex (le_max_right b e) (min_le_right δ ε)
  have hbefore : ∀ i < k, level s N θ i ≤ j := by
    intro i hi'
    refine s.grid.first_le ?_
    exact ((Real.log_le_iff_le_exp (d.fit.pos (hi'.trans_le hk).le)).mpr (hi i hi')).trans ht.2
  obtain ⟨Z,hZ,hz⟩ := prefix_slice hn'.ne' (d.prefix_short_all hσ hk X hj ht hbefore x) hY
    (hy _ le_rfl)
  exact ⟨Z,hZ,(hz.mono hsmall).up_to hx⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
