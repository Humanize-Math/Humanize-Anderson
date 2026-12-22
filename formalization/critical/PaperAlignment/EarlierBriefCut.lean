import PaperAlignment.EarlierBriefReport

/-! Deterministic integral weights after restriction to polynomially many cells at equal heat ratios. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefCutUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

variable {δ : ℝ} {hδ : 0 < δ}

def briefOmit (g : BriefRule q hδ) (A : ℝ) (n : ℕ) :=
  Real.exp (-(g.κ/3*A^2))*(briefUnit g A n*(radialCost
    (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2)*shortProbeConstant δ

theorem brief_omit_nn (g : BriefRule q hδ) (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ briefOmit g A n := by
  have hh := brief_unit_nn g hA n
  unfold briefOmit shortProbeConstant
  positivity

theorem brief_omit_cost (g : BriefRule q hδ) (n : ℕ) (h K : ℝ) :
    ∀ᶠ A in atTop, briefOmit g A n * Real.exp ((h+41)*A) ≤ Real.exp (-K*A) := by
  let U := (stripPulse g.hκ*g.L)^2 *
    (radialCost (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2 * shortProbeConstant δ
  let f := n*7+6
  have hκ := g.hκ
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (3*(1+(f:ℝ)+h+41+K)/g.κ)] with A hc ha ht
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hw : U*A^f ≤ Real.exp A * Real.exp A^f :=
    mul_le_mul (hc.trans he) (pow_le_pow_left₀ ha he _) (pow_nonneg ha f) (Real.exp_pos _).le
  have hh : briefOmit g A n = (U*A^f)*Real.exp (-(g.κ/3*A^2)) := by
    unfold U f briefOmit briefUnit
    ring
  rw [hh]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp ht) ha]


def BriefAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (g : BriefRule q hδ) (m₀ : ℕ) (p : PT) (z : ℕ → Ω) (R : ℝ) :=
  let τ := s.scheduled d.fit d.small hi
  let r := Real.exp y
  let J := briefUnit g A m₀
  let Q := J * (radialCost (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2
  let D := stripEnvelope p r g.κ (J/r^8)
  Integrable D ν₂ ∧ (∫ u, D u ∂ν₂) ≤ Q ∧
    ∃ V : PT → ℂ, PriceKernel p r g.κ Q V ∧
      (∀ u, ‖V u‖ ≤ D u ∧ ∀ m : ℝ, m*r ≤ dist u.1 p.1 + dist u.2 p.2 →
        ‖V u‖ ≤ Real.exp (-(g.κ/3*m))*D u) ∧
      ‖d.shortPointOld e hδ hi X z p - ∫ u, V u * d.shortRowEntry hδ hi X τ.bound τ.arc u z ∂ν₂‖ ≤ R


variable {e : s.Shot y} {X : TangentV} {g : BriefRule q hδ} {p : PT} {z : ℕ → Ω}

def BriefCutAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV)
    (g : BriefRule q hδ) (f : ℕ) (p : PT) (z : ℕ → Ω) (R : ℝ) :=
  let τ := s.scheduled d.fit d.small hi
  let r := Real.exp y
  let J := briefUnit g A (f*2)
  let Q := J * (radialCost (show 0 < g.κ/4 from div_pos g.hκ (by norm_num)))^2
  let D := stripEnvelope p r g.κ (J/r^8)
  let tile := (Seed.cover (d.fit.pos hi)).some
  Integrable D ν₂ ∧ (∫ u, D u ∂ν₂) ≤ Q ∧
  ∃ (I₁ I₂ : Finset (Fin tile.n)),
    (I₁.card:ℝ) ≤ (2*(A^(f+2)+2)+1)^4 ∧ (I₂.card:ℝ) ≤ (2*(A^(f+2)+2)+1)^4 ∧
    (∀ u ∈ stripBox p (A^2*r), tile.label u.1 ∈ I₁ ∧ tile.label u.2 ∈ I₂) ∧
    ∃ V : PT → ℂ, Integrable V ν₂ ∧
      (∀ u ∉ stripBox p (A^2*r), V u = 0) ∧
      (∀ u, ‖V u‖ ≤ D u ∧ ∀ m : ℝ, m*r ≤ dist u.1 p.1 + dist u.2 p.2 →
        ‖V u‖ ≤ Real.exp (-(g.κ/3*m))*D u) ∧
      ‖d.shortPointOld e hδ hi X z p - ∫ u, V u * d.shortRowEntry hδ hi X τ.bound τ.arc u z ∂ν₂‖ ≤ R

variable {d} in
theorem BriefAt.cut {hi : i ≤ endIndex} (h : d.BriefAt hi e X g (f*2) p z R)
    (hδ' : δ ≤ 1/32) (hr : Real.exp y/(⌊A⌋₊:ℝ)^f ≤ rad i) :
    d.BriefCutAt hi e X g f p z
      (R + briefOmit g A (f*2)*((d.site hi).S * ‖d.current hi hi X z‖)) := by
  let r := Real.exp y
  let τ := s.scheduled d.fit d.small hi
  let Y := briefUnit g A (f*2)
  let b := d.site hi
  let T := d.current hi hi X z
  let S := stripBox p (A^2*r)
  have hA := s.pos
  have hb := d.fit.pos hi
  have hb' : rad i ≤ 1 := (Real.log_nonpos_iff hb.le).mp ((d.radius_upper hi).trans
    (by linarith only [s.pos]))
  have hn : (0:ℝ) < ⌊A⌋₊ := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hc : r ≤ A^f*rad i := ((div_le_iff₀' (by positivity : 0 < (⌊A⌋₊:ℝ)^f)).mp hr).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.floor_le hA.le) f) hb.le)
  obtain ⟨I,J,hI,hJ,hij⟩ := strip_cell_pair p hb hb' (by positivity : 0 < A^(f+2))
    (show A^2*r ≤ A^(f+2)*rad i from (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq
      (by rw [pow_add];ring))
  obtain ⟨hD,hM,hv⟩ := h
  obtain ⟨V,hV,hb₀,hvb⟩ := hv
  have hm := stripBox_meas p (A^2*r)
  refine ⟨hD,hM,I,J,hI,hJ,hij,S.indicator V,hV.1.indicator hm,
    fun _ hu => Set.indicator_of_not_mem hu _,?_,?_⟩
  · intro u
    by_cases hz : u ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hb₀ u
    rw [Set.indicator_of_not_mem hz,norm_zero]
    have h₀' := (norm_nonneg _).trans (hb₀ u).1
    exact ⟨h₀',fun _ _ => mul_nonneg (Real.exp_pos _).le h₀'⟩
  have hS : b.S ≤ 1 := by
    change (d.site hi).S ≤ 1
    rw [d.site_time]
    exact pow_le_one₀ hb.le hb'
  let F (u : PT) := d.shortRowEntry hδ hi X τ.bound τ.arc u z
  have he (u : PT) : F u = Reading.shortReport b.positive hδ T u :=
    d.strip_row hi X z hδ u
  have hF : Continuous F := by
    rw [funext he]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel (mul_pos hδ b.positive) T)
  have hf (u : PT) : ‖F u‖ ≤ shortProbeConstant δ * (b.S*‖T‖) := by
    rw [he];exact strip_short_report hδ b.positive hS (hδ'.trans (by norm_num)) T u
  have hB := (norm_nonneg _).trans (hf p)
  have ht := strip_tail (p:=p) (R:=A^2) (Real.exp_pos y) g.hκ (brief_unit_nn g hA.le (f*2)) hB hF hf
    hV.1 (fun u => (hb₀ u).2 (A^2))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ u, V u * F u ∂ν₂) _).trans
    (add_le_add hvb (ht.trans_eq ?_))
  unfold briefOmit b T
  ring


variable {d} in
theorem BriefCutAt.mono {hi : i ≤ endIndex}
    (h : d.BriefCutAt hi e X g f p z R)
    (hR : R ≤ L) : d.BriefCutAt hi e X g f p z L := by
  obtain ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hc,h⟩ := h
  exact ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hc,h.trans hR⟩

variable {d} in
theorem BriefCutAt.zero {hi : i ≤ endIndex}
    (h : d.BriefCutAt hi e X g f p z R)
    (hc : d.current hi hi X z = 0) (hL : 0 ≤ L) : d.BriefCutAt hi e X g f p z L := by
  obtain ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hv,h⟩ := h
  refine ⟨hD,hM,I,J,hI,hJ,hij,V,hV,hZ,hv,?_⟩
  rw [d.brief_old_pair]
  simpa only [d.strip_row,hc,Reading.shortReport,physicalHeatSmoothedKernel,
    ContinuousLinearMap.zero_apply,inner_zero_right,mul_zero,integral_zero,sub_zero,norm_zero] using hL


#print axioms BriefAt.cut
#print axioms BriefCutAt.zero


end Board
end Gauge
end Critical.Shield.Method.Vary
end