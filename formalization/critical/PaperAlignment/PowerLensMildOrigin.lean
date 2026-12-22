import PaperAlignment.PowerLensMildFull
import PaperAlignment.PowerLensMildFar
import PaperAlignment.PowerLensMildJoinOrigin
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildOriginulObservationsiEarlierTrialAll3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
set_option maxHeartbeats 1800000

theorem mild_jump_initial {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b₀ : ℝ) (hb₀' : 0 ≤ b₀) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {q : Plan β} (m : Method q.setup), historyExponent m = b₀ →
      ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ F : ℕ,
        ∃ (a : ℕ) (τ : ℝ), 0 < τ ∧
        ∀ M : ℝ, ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          Real.exp y ≤ (⌊A⌋₊:ℝ)^F * Tangent.Radii.radius N A θ 0 →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          TrialBudget s (-A,x₀,0) (Tangent.Radii.radius N A θ 0) X H →
            d.MildPaper hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H := by
  filter_upwards [mild_initial_all hσ uσ W φ b₀ hb₀' hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro q m hprice K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [hp m hprice hs hcover hsc family hh hδ hgauge K₀ hK hK',
    SensorSetup.mild_supp_motions hσ uσ hs hsc hb family hT hh hδ hβ hgauge (by linarith only [hK]) hK',
    mild_jump_far_rows hσ uσ family hh hb hδ hβ hcover hK',
    jump_reserve_history family hh hb hδ hβ hT hcover] with R hp hm hf hb₀
  filter_upwards [hp,hm,hf,hb₀] with J hp hm hf hb₀
  obtain ⟨δ₀,γ₀,hδ₀,hγ₀,E,hE,hf⟩ := hf
  intro θ hθ f
  obtain ⟨j,δ,hγ,hp⟩ := hp hθ (f+2)
  obtain ⟨κ,η,_,hη,_,hm⟩ := hm hθ
  have he : 0 < E := by linarith only [hE]
  let ρ := min (min δ₀ γ₀) (min (min η δ) (1/E))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ₁ : ρ ≤ min (min δ₀ γ₀) (min (min η δ) (1/E)) := le_rfl
  simp only [le_min_iff] at hρ₁
  obtain ⟨a,hpoly⟩ := mild_first_polynomial φ m θ κ η f j
  refine ⟨a,ρ,hρ,?_⟩
  intro M
  filter_upwards [hp M,hm M,hf M,hb₀,hpoly,trial_jump_short_global_moments hσ W φ m B hh
    (uσ.trans (by norm_num)),eventually_ge_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hm hf hb₀ hpoly hg hN hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have ha := hN.trans d.fit.low
  have hA : 1 ≤ A := by linarith only [ha]
  have hH := hX.nn
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  have hA₀ : 1 ≤ (⌊A⌋₊:ℝ) := by
    linarith only [ha,Nat.lt_floor_add_one A]
  have hcut' := hcut.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hA₀ (show f ≤ f+2 by omega)) (d.fit.pos (Nat.zero_le _)).le)
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hex := d.earlier_shot_horizon e hβ hk hl hu
  have hwin : d.MildNearWindow e hσ k (f+2) κ η K₀ := d.mild_near_window e hσ hr hk hl
    (by linarith only [hN]) (hm.2 d hr hplate hpos hsize hrun e hex.1 hex.2.1)
  have hw₀ : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x₀.2.1)]
  have h₀' := ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (hpoly A d.fit.low)
  have h₁ : d.MildRange hσ e X k H K₀ ρ (mildFirstFactor φ m N θ A κ η f j) := by
    intro l hj hj'
    exact mild_join_origin (d:=d) (e:=e) hσ hk hX hl hcut' hQ hK hρ hρ₁.2.1.1 hρ₁.2.1.2
      hρ₁.1.1 hρ₁.1.2 ((le_div_iff₀ he).mp hρ₁.2.2) hA
      (fun {l} hl p => hg d hw₀ hv X hX hl e p)
      (hb₀ d hx hrun hfilter e (by simp; positivity) (by simp; positivity)) hwin
      (hf d hr hx hrun hk y hl hu e X hX) j (hp d hr hx hrun hk y hl hu hcut' e X hX) hj hj'
  have h₂ : d.MildRange hσ e X k H K₀ ρ (A^a) := by
    intro l hj hj'
    exact mild_range_grow hσ (e:=e) ((mul_nonneg (Real.exp_pos _).le hH).trans hQ) h₁ h₀' hj hj'
  exact ⟨mild_range_geometry hσ (e:=e) hk.le hr hl hm.1 h₂,
    mild_range_rare hσ (e:=e) (by linarith only [ha]) hK hH hQ h₂⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
