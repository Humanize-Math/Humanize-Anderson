import Critical.TangentDuoPilot
import Critical.OriginSlopeForm
import Critical.TangentThirdComponents
import Critical.TangentThirdWarmMode
import Critical.TangentThirdGuarded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotSpeedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoPilotSpeedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}

/-- Complex second moment with the actual representative on the safety set. -/
def PilotPrice (P : ProbabilityMeasure Ω) (X : Ω → ℂ) (A : ℝ) :=
  Integrable X (P : Measure Ω) ∧ SquareBound (P : Measure Ω) (Trajectory.centeredRead P X) A

namespace Drive
variable (d : Drive s w v)

local notation "ε₀" => torusOperatorMode 1

theorem pilot_total (l₀ l₁ : PAM4D.Grid 4) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max φ.radius 2 ≤ L) :
    let a := d.home.readTape hj.le hy
    let V := Outer.Residual.entry a (d.primary j) (d.velocity j E) (ε₀ l₀) (ε₀ l₁)
    (∫ z, ‖Trajectory.centeredRead (Seed.product P) V z‖^2 ∂ν₀) ≤
      variancePrice σ K C β κ J L ρ τ := by
  intro a V
  have hs := h.frame.lower
  have hσ : Real.sqrt (RealAxis.HeatSymbol.time (-y)) = σ :=
    (congrArg Real.sqrt h.frame.time).trans (Real.sqrt_sq hs.le)
  have hh : 2*(max φ.radius 2 * Real.sqrt (RealAxis.HeatSymbol.time (-y))) ≤ L*σ := by
    rw [hσ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd hs.le
  have hL : 0 < L := by linarith only [h.radius]
  apply h.carriers l₀ l₁ ht
  intro i₁ i₂ i₃ i₄ f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ hi hk hl
  have hv := d.independent hj hy hu i₁ i₃ (mul_pos hL hs) hh hl
  let Q := σ^2*magnitude J K β
  exact ⟨_,_,hv.comp (d.sketch_meas a i₁ i₂ (L*σ) Q f₁ f₂)
    (d.sketch_meas a i₃ i₄ (L*σ) Q f₃ f₄),
    d.price_shift hw hj.le hy hA hE he ht hp hc h h₁ h₂ hi,
    d.price_shift hw hj.le hy hA hE he ht hp hc h h₃ h₄ hk⟩

theorem pilot_moment (l₀ l₁ : PAM4D.Grid 4) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (hA : 1 ≤ (⌊A⌋₊:ℝ))
    (hE : MeasurableSet E) (he : E ⊆ d.home.safe j)
    (ht : 0 ≤ τ) (hp : (ν₀).real Eᶜ ≤ τ^2)
    (hc : m.cost s.grid ⌊A⌋₊ j ≤ L*σ)
    (h : Thin (Seed.product P) (d.home.readTape hj.le hy) (d.primary j)
      (d.velocity j E) σ K C κ J L ρ)
    (hu : d.home.data.i.ε^2 ≤ RealAxis.HeatSymbol.time (-y)) (hd : 2*max φ.radius 2 ≤ L)
    (hM : 0 ≤ M) (hb : variancePrice σ K C β κ J L ρ τ ≤ M^2) :
    let b := d.home.contact hj.le hy
    let V := E.indicator (fun z => variation b (d.home.earlierJet j v z) z (ε₀ l₀) (ε₀ l₁))
    PilotPrice (Seed.product P) V M := by
  intro b V
  let a := d.home.readTape hj.le hy
  let e := ε₀ l₀
  let e' := ε₀ l₁
  let U := Outer.Residual.entry a (d.primary j) (d.velocity j E) e e'
  have heq : U =ᵐ[ν₀] V := d.physical_eq hw hj.le hy hE he e e'
  have hs := h.frame.lower
  have hK := h.frame.cost
  have hJ := h.cost
  have hd' := q.beta
  let D := fun f : H => (1+K/β)*‖f‖
  have hd₀ (f) : 0 ≤ D f := by unfold D;positivity
  have hv (f : H) (z : Tape j) : ‖state a z f‖ ≤ D f := by
    refine (norm_sub_le _ _).trans ((add_le_add le_rfl ((a.G z).le_of_opNorm_le
      (a.solve z).choose_spec.2 _)).trans ?_)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((a.b.V z).le_opNorm _)
      (div_nonneg a.positive.le hd'.le))).trans ?_
    have he' : a.S * ‖a.b.V z‖ ≤ K := h.frame.bound z
    unfold D
    rw [add_mul,one_mul]
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he' hd'.le) (norm_nonneg _))
  have he₀ : ∀ᵐ z ∂ν₀, ‖U z‖ ≤ D e*(J/σ^2*D e') := by
    filter_upwards [h.bound] with z hz
    have hc' : ‖d.velocity j E z‖ ≤ J/σ^2 := (le_div_iff₀' (by positivity)).mpr hz
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hv _ _) (((d.velocity j E z).le_opNorm _).trans
      (mul_le_mul hc' (hv _ _) (norm_nonneg _) (by positivity))) (norm_nonneg _) (hd₀ e))
  have hr := RMS.exception (P:=Seed.product P) (X:=U) (h.meas _ _) (le_refl 0)
    (by positivity : 0 ≤ D e*(J/σ^2*D e')) MeasurableSet.univ zero_le_one
    (by simp) he₀ (.of_forall fun _ hz => absurd (Set.mem_univ _) hz)
  have hh : (fun z => ‖Trajectory.centeredRead (Seed.product P) U z‖^2) =ᵐ[ν₀]
      (fun z => ‖Trajectory.centeredRead (Seed.product P) V z‖^2) := by
    filter_upwards [heq] with z hz
    rw [Trajectory.centeredRead,Trajectory.centeredRead,hz,integral_congr_ae heq]
  refine ⟨hr.int.congr heq,hM,hr.center.energy.int.congr hh,?_⟩
  rw [← integral_congr_ae hh]
  exact (d.pilot_total l₀ l₁ hw hj hy hA hE he ht hp hc h hu hd).trans hb

end Drive

local notation "ε₀" => torusOperatorMode 1

namespace Room
open Outer.Modulation Shot
open Alarm.OffBall.Collar
variable (h : s.Room w)

theorem pilot_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    let b := h.contact r.bound r.arc
    h.Activation j (Real.exp (-β*A)) →
    ∀ {E : Set (ℕ → Ω)}, MeasurableSet E → E ⊆ h.safe j →
    (ν₀).real Eᶜ ≤ Real.exp (-64*A) →
    ∀ (v : Input) (l₀ l₁ : PAM4D.Grid 4), (∀ᵐ z ∂(ν₀).restrict E, σ^2*h.weightAt v z ≤ allowance β A) →
    let V := E.indicator (fun z => variation b (h.earlierJet j v z) z (ε₀ l₀) (ε₀ l₁))
    PilotPrice (Seed.product P) V (root N^(-200:ℤ)) := by
  obtain ⟨D,U,C,κ,-,-,hC,hκ,h₁⟩ := read_ready W φ m hprof B
  obtain ⟨U₀,h₀⟩ := eventually_atTop.mp (h₁.and ((price_limit q.beta
    (by linarith only [hu] : β ≤ 1) hκ (abs_nonneg _) hC (B:=replayCost q 2 B)).and
    ((rare_count q.beta q.setup.loss.K).and ((allowance_length q.beta).and
      (small_sections q.setup.beta)))))
  filter_upwards [eventually_ge_atTop U₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B)),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop (startFactor B),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (2*max φ.radius 2),
    length_rate q.beta,velocity_allowance W φ m B] with N hn hx hx' hj hf h₄ h₅ h₆ h₇ hl ht
  intro A θ s w hw p hp h r σ j b ha E hE he hm v l₀ l₁ hv V
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have heq : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hε,hε',-⟩ := h.plate_physical hp p hx hx' hj hf heq
  have hσ : Real.sqrt b.S = σ := heq ▸ Real.sqrt_sq hs.le
  have ht₀ : s.grid.t j ≤ σ^2 := (s.grid.onArc r.bound r.arc).before.trans_eq heq
  obtain ⟨hc,hd,hr,hx₀,he'⟩ := h₀ A (hn.trans p.low)
  have hfr : Frame (h.readTape hi.le r.arc) σ (replayCost q 2 B*A) C κ := by
    rw [← hσ]
    exact (hc h hp.1 hi r.arc hε hε').2.1
  have hu₀ : σ ≤ 1 := hσ ▸ (he' _ (s.grid.onArc r.bound r.arc).short).1
  have hA := h₄.trans p.low
  have hAp := s.pos
  have h₂ : A ≤ A^2 := by nlinarith only [hA]
  have hhh : 8 ≤ A^2 := by nlinarith only [hA]
  have h₈ : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊A⌋₊ from Nat.le_floor (by push_cast;linarith only [hA]))
  have hσ₀ : Real.exp (-2*A) ≤ σ := by
    refine le_trans ?_ (show h.data.i.ε ≤ σ from
      le_of_sq_le_sq (hε.trans_eq heq) hs.le)
    rw [data,record_scale,Real.exp_le_exp]
    linarith only [hA,(Plate.limits hp s.pos.le).2]
  let X := allowance β A
  have hX : 0 < X := hx₀.pos
  obtain ⟨d⟩ := drive_exists hw v
  have hh := ht s p j hi ht₀
  have hJ : ∀ᵐ z ∂(ν₀).restrict E,
      2*(1+amplification m)^j*(σ^2*h.weightAt v z) ≤ X^4 := by
    filter_upwards [hv] with z hz
    have hg : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
    refine (mul_le_mul (mul_le_mul hx₀.big hh
      (pow_nonneg (by have := amplification_nonneg m;positivity) _) hX.le) hz
      (by positivity) (by positivity)).trans ?_
    rw [← sq,← pow_succ]
    exact pow_le_pow_right₀ hx₀.unit (by decide)
  have hthin := d.thin_velocity hw hi r.arc hE he hfr hu₀ hhh
    (Real.exp_pos _).le ha (by positivity : 0 < A^4) (radius_cover s p hA (h₅.trans p.low))
    (by positivity : 0 ≤ X^(-300:ℤ)) (hr ((Nat.cast_le.mpr hi.le).trans s.grid.count))
    (by positivity : 0 ≤ X^4) hJ
  have hn' := zero_lt_one.trans p.positive
  have hnx : 0 < root N := Real.rpow_pos_of_pos hn' _
  apply d.pilot_moment l₀ l₁ hw hi r.arc h₈ hE he (Real.exp_pos (-32*A)).le
    (by rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-32*A) = -64*A by push_cast;ring];exact hm)
    (padded s hi (h₆.trans p.low) hs ht₀) hthin hε ((h₇.trans p.low).trans h₂) (by positivity)
  exact (hd hσ₀).trans (pow_le_pow_left₀ (by positivity) (hl p.low) 2)

end Room
open Room Shot
variable (h : s.Room w)

def pilotChange (j : ℕ) (hj : j ≤ s.grid.k) (y : ℝ) (hy : y ∈ s.grid.arc j)
    (v : Input) (N : ℝ) :=
  ∀ l₀ l₁ : PAM4D.Grid 4,
  let b := h.contact hj hy
  let V := (h.safe j).indicator (fun z => variation b (h.earlierJet j v z) z (ε₀ l₀) (ε₀ l₁))
  PilotPrice (Seed.product P) V (root N^(-200:ℤ))

theorem pilot_three (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let Z := fun v => pilotChange h j r.bound _ r.arc v N
    Z (scalarMove σ) ∧ Z (noiseMove w) ∧ ∀ u : MatrixData, ‖u‖ ≤ 1 → Z (kineticMove u) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta (B*(Real.exp 1)^2) 1).and
    (allowance_poly q.beta ((q.setup.potential+1)*startFactor B) 1)))
  filter_upwards [pilot_uniform W φ m hprof B J hu,eventually_ge_atTop U] with N hn hl
  intro A θ s w hw p hp h r σ j ha hs Z
  obtain ⟨hx,hb,hr⟩ := hU _ (hl.trans p.low)
  rw [pow_one] at hb hr
  obtain ⟨h₁,h₂,h₃⟩ := h.basic_quiet hp p hx.unit hb hr r.bound
  have ht := hn hw p hp ha (h.safe_meas r.bound) (Set.Subset.refl _)
    (hs.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -64*A)))
  exact ⟨fun i j => ht _ i j h₁, fun i j => ht _ i j h₂, fun u hu i j => ht _ i j (h₃ u hu)⟩

end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.PilotPrice
open MeasureTheory Trajectory.FirstContact.Outer.Residual Tangent.Origin
open Set
open scoped ComplexConjugate
set_option maxHeartbeats 560000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X Y : Ω → ℂ} {A B C J M : ℝ}
local notation "μ" => (P : Measure Ω)

theorem of_charged (h : Trajectory.FirstContact.Outer.Residual.Charged P X C) : PilotPrice P X C :=
  ⟨h.1,h.2.pos,h.2.energy.int,h.2.energy.bound⟩

theorem same (h : PilotPrice P X C) (he : X =ᵐ[μ] Y) : PilotPrice P Y C := by
  have hh : (fun z => ‖Trajectory.centeredRead P X z‖^2) =ᵐ[μ] fun z => ‖Trajectory.centeredRead P Y z‖^2 := by
    filter_upwards [he] with z hz
    rw [Trajectory.centeredRead,Trajectory.centeredRead,hz,integral_congr_ae he]
  exact ⟨h.1.congr he,h.2.pos,h.2.int.congr hh,(integral_congr_ae hh).ge.trans h.2.bound⟩

theorem relax (h : PilotPrice P X C) (hc : C ≤ M) :
    PilotPrice P X M := ⟨h.1,h.2.relax hc⟩

theorem add (h : PilotPrice P X C) (k : PilotPrice P Y J) :
    PilotPrice P (fun z => X z+Y z) (C+J) := by
  refine ⟨h.1.add k.1,h.2.plus k.2 ((h.1.add k.1).sub (integrable_const _)) ?_⟩
  intro z
  simp only [Trajectory.centeredRead,Pi.sub_apply,Pi.add_apply,integral_add h.1 k.1]
  rw [add_sub_add_comm]
  exact norm_add_le _ _

theorem sub (h : PilotPrice P X C) (k : PilotPrice P Y J) :
    PilotPrice P (fun z => X z-Y z) (C+J) := by
  refine ⟨h.1.sub k.1,h.2.plus k.2 ((h.1.sub k.1).sub (integrable_const _)) ?_⟩
  intro z
  simp only [Trajectory.centeredRead,Pi.sub_apply,integral_sub h.1 k.1]
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

theorem scale (h : PilotPrice P X C) (r : ℂ) :
    PilotPrice P (fun z => r*X z) (‖r‖*C) := by
  refine ⟨h.1.const_mul _,mul_nonneg (norm_nonneg _) h.2.pos,?_,?_⟩
  · simp only [Trajectory.centeredRead,integral_const_mul,← mul_sub,norm_mul,mul_pow]
    exact h.2.int.const_mul _
  simp only [Trajectory.centeredRead,integral_const_mul,← mul_sub,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left h.2.bound (sq_nonneg _)

theorem scale_le (h : PilotPrice P X C) (r : ℂ) (hr : ‖r‖ ≤ A) :
    PilotPrice P (fun z => r*X z) (A*C) :=
  (h.scale r).relax (mul_le_mul_of_nonneg_right hr h.2.pos)

theorem conjugate (h : PilotPrice P X C) :
    PilotPrice P (fun z => conj (X z)) C := by
  refine ⟨?_,h.2.pos,?_,?_⟩
  · refine h.1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.1.1) (.of_forall fun x => ?_)
    rw [Complex.norm_conj]
  · simp only [Trajectory.centeredRead,integral_conj,← map_sub,Complex.norm_conj]
    exact h.2.int
  simp only [Trajectory.centeredRead,integral_conj,← map_sub,Complex.norm_conj]
  exact h.2.bound

theorem neg (h : PilotPrice P X C) : PilotPrice P (fun z => -X z) C := by
  simpa only [norm_neg,norm_one,one_mul,neg_mul] using h.scale (-1)

theorem const (P : ProbabilityMeasure Ω) (r : ℂ) :
    PilotPrice P (fun _ => r) 0 := by
  refine ⟨integrable_const _,le_rfl,?_,?_⟩ <;> simp [Trajectory.centeredRead]

theorem direct (hi : Integrable X μ) (hc : SquareBound μ X C) :
    PilotPrice P X (2*C) := by
  have hh : SquareBound μ (fun _ => (1:ℝ)) 1 := ⟨zero_le_one,integrable_const _,by simp⟩
  have hb : (∫ z, ‖X z‖ ∂μ) ≤ C := by
    simpa using (hc.cross hh).2
  have hu := (norm_integral_le_integral_norm X).trans hb
  have hz : SquareBound μ (fun _ => ∫ z,X z ∂μ) C := by
    refine ⟨hc.pos,integrable_const _,?_⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [two_mul]
  exact ⟨hi,hc.plus hz (hi.sub (integrable_const _)) (fun _ => norm_sub_le _ _)⟩

theorem outside {Z : Set Ω} (h : PilotPrice P X C)
    (hz : MeasurableSet Z) (hk : ∀ z, ‖X z‖ ≤ B)
    (hm : 0 ≤ M) (he : (μ).real Zᶜ*B^2 ≤ M^2) :
    PilotPrice P (Z.indicator X) (C+2*M) := by
  have hf : SquareBound μ (Zᶜ.indicator X) M := by
    have hg : Integrable (Zᶜ.indicator (fun _ => B^2)) μ :=
      (integrable_const _).indicator hz.compl
    have hh (z) : ‖Zᶜ.indicator X z‖^2 ≤ Zᶜ.indicator (fun _ => B^2) z := by
      by_cases h₀ : z ∈ Zᶜ
      · rw [indicator_of_mem h₀,indicator_of_mem h₀]
        exact pow_le_pow_left₀ (norm_nonneg _) (hk z) 2
      · simp [indicator_of_not_mem h₀]
    have hi : Integrable (fun z => ‖Zᶜ.indicator X z‖^2) μ := by
      refine hg.mono' ((h.1.indicator hz.compl).norm.aestronglyMeasurable.pow 2)
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hh z
    refine ⟨hm,hi,(integral_mono hi hg hh).trans ?_⟩
    rw [integral_indicator hz.compl,setIntegral_const,smul_eq_mul]
    exact he
  rw [show Z.indicator X = fun z => X z - Zᶜ.indicator X z by
    funext z; by_cases h' : z ∈ Z <;> simp [h']]
  exact h.sub (direct (h.1.indicator hz.compl) hf)

open Tangent.Cubic

theorem pair_le (h : PilotPrice P X A) (k : PilotPrice P Y B) :
    ‖pair μ X Y‖ ≤ A*B := by
  let F := Trajectory.centeredRead P X
  let G := Trajectory.centeredRead P Y
  let a := avg μ X
  let b := avg μ Y
  have hf : Integrable F μ := h.1.sub (integrable_const _)
  have hg : Integrable G μ := k.1.sub (integrable_const _)
  obtain ⟨hi,hh⟩ := h.2.cross k.2
  have hu : Integrable (fun z => F z * G z) μ :=
    hi.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun _ => (norm_mul _ _).le)
  have he : X*Y = (fun z => F z*G z) + (fun z => a*G z) + (fun z => X z*b) := by
    funext z
    change X z*Y z = (X z-a)*(Y z-b)+a*(Y z-b)+X z*b
    ring
  have he₀ : (∫ z,G z ∂μ) = 0 := by
    simp [G,Trajectory.centeredRead,integral_sub k.1 (integrable_const _)]
  have hi₀ : Integrable (fun z => F z*G z+a*G z) μ := hu.add (hg.const_mul _)
  rw [pair,he,avg]
  simp only [Pi.add_apply]
  rw [integral_add hi₀ (h.1.mul_const b),
    integral_add hu (hg.const_mul _),integral_const_mul,he₀,mul_zero,add_zero,integral_mul_const]
  change ‖(∫ z,F z*G z ∂μ) + a*b - a*b‖ ≤ _
  rw [add_sub_cancel_right]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  exact hh

theorem d2_le {U V : Slot Ω} {U' V' : ℝ}
    (hu : PilotPrice P U.value A) (hv : PilotPrice P V.value B)
    (du : PilotPrice P U.tangent U') (dv : PilotPrice P V.tangent V') :
    ‖d2 μ U V‖ ≤ U'*B+A*V' :=
  (norm_add_le _ _).trans (add_le_add (du.pair_le hv) (hu.pair_le dv))

end Critical.Shield.Method.Vary.Gauge.PilotPrice

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance duoPilotCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => PAM4D.Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Shot

variable {σ : ℝ}

/-- Pairing read against two independent external modes. -/
def carrierAccount (S : ℝ) (X Y : (ℕ → Ω) → Op) (l k : PAM4D.Grid 4) (z : ℕ → Ω) :=
  (S:ℂ)⁻¹ * ⟪X z (e l),Y z (e k)⟫_ℂ

def primaryRate (φ : UnitTorusMollifier) (J β : ℝ) :=
  1+Real.sqrt (rawScale φ)+Real.sqrt (liftPrice (rawScale φ) J β)

theorem identity_spot {j : ℕ} : Spot (fun (_ : Tape j) => (1:Op)) 1 := by
  refine ⟨zero_le_one,fun f => measurable_const,fun z => ?_,fun hi _ => hi,by intro _ _ _ _ _ _ _; rfl⟩
  exact ContinuousLinearMap.norm_id_le

theorem identity_fourth {j : ℕ} {u : (ℕ → Ω) → Tape j} :
    Illuminated (P := Seed.product P) u (fun _ => (1:Op)) 1 := by
  intro f
  simp only [one_mul,ContinuousLinearMap.one_apply]
  exact ⟨sq_nonneg _,fun _ => sq_nonneg _,measurable_const,integrable_const _,by simp⟩

theorem carrier_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-β*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let X := liftOp a
    let T := lit h.data.i B a.S φ W
    let M := root N*(beamRate A*amplitudeSq h.data.i a.S h.data.g)/16
    let V := root N*(primaryRate φ J β*Real.sqrt (amplitudeSq h.data.i a.S h.data.g))/16
    ∀ l k : PAM4D.Grid 4,
    Trajectory.FirstContact.Outer.Residual.Charged (Seed.product P) (carrierAccount a.S X X l k) M ∧
    Trajectory.FirstContact.Outer.Residual.Charged (Seed.product P) (carrierAccount a.S X T l k) M ∧
    Trajectory.FirstContact.Outer.Residual.Charged (Seed.product P) (carrierAccount a.S X (fun z => T z * X z) l k) M ∧
    Trajectory.FirstContact.Outer.Residual.Charged (Seed.product P) (carrierAccount a.S (fun _ => 1) X l k) V ∧
    Trajectory.FirstContact.Outer.Residual.Charged (Seed.product P) (carrierAccount a.S (fun _ => 1) T l k) V := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := read_ready W φ m hprof B
  have hv : 0 ≤ rawScale φ := by unfold rawScale; positivity
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _
  let d := D+16
  have hd : 16 ≤ d := by unfold d; linarith only [hD]
  have hd' : D ≤ d := by unfold d; linarith
  have hk := half_pos hκ
  have h₀ := beam_rate hE.le hb (abs_nonneg B) hC q.setup.beta (J := J) hv
  filter_upwards [h₁,small_sections q.setup.beta,read_controlled W φ m B J q.beta hJ,
    h₀,resolve 1 d 5 hk,eventually_ge_atTop (16:ℝ)] with A hn hn' ht₀ ha₀ hN h₅
  intro s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' X T M V l k
  let r := Real.sqrt (time (-y))
  let a' := h.readTape hj.le hy
  let U := m.restoredTape W φ h.data.i s.grid j
  let Y := liftOp a'
  let Z := lamp (j := j) h.data.i B a.S
  let Q := amplitudeSq h.data.i a.S h.data.g
  let B' := a.S*(B/h.data.i.ε^2)
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',-⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn h hA hj hy hu hx'
  have ht' := ht₀ h hA hlo hhi hj.le hy hr hm hu hx'
  have hU := m.restoredTape_meas W φ h.data.i s.grid j
  have hY : Beam Y r (beamPrice E (B₀*A) C β) d (κ/2) :=
    hf.lift (by intro R hR x₁ x₂ x₃ hm₁; exact ha ((mul_le_mul_of_nonneg_right hd' hw.le).trans hR) hm₁) hE.le hd hκ
  have hB := (s.start 0).hb
  have hZ : Spot Z B' := lamp_spot h.data.i hB.le a.positive
  have hZ' (z : ℕ → Ω) : Z (U z) = T z := by
    change (a.S:ℂ) • torusMultiplication (clampedPotential B h.data.i.strength h.data.i.ε
      (Resampling.field φ (Seed.copy W 0) h.data.i (restore W z))) = _
    rw [restore_field W φ]
    rfl
  have hY' (z : ℕ → Ω) : Y (U z) = X z := h.bright_eq hj.le hy z
  have hy₀ : Illuminated (P := Seed.product P) U Y (liftPrice (rawScale φ) J β*Q) := by
    intro f
    simp_rw [hY']
    exact ht'.lift f
  have hz₀ : Illuminated (P := Seed.product P) U Z (rawScale φ*Q) :=
    ht'.toFree.lamp_bound hB.le hU (restore_field W φ h.data.i)
  have hi := h.data.i.positive
  have hp := a.positive
  have hQ : 1 ≤ A*Q := by
    have hu' := (point_scale h.data hu hJ hm).1
    rw [show Q = h.data.g^2*(a.S^2/h.data.i.ε^4) by unfold Q amplitudeSq;ring,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hlo hu'
  have hc := ha₀ hQ (show 0 ≤ a.S/h.data.i.ε^2 by positivity)
    (by rw [div_pow,← pow_mul];exact hx')
  rw [abs_of_pos hB,show B*(a.S/h.data.i.ε^2) = B' by unfold B'; ring] at hc
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆,c₇⟩ := hc
  have h₂ : Invoice (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) N (readRadius A) :=
    ⟨hN c₇ hM hM' (by positivity) (by rw [one_mul]),hw',hk,hU,
      fun hR hr' => hs hR ((mul_le_mul_of_nonneg_right hd' hw.le).trans hr')⟩
  have h₃ : Priced (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) Y :=
    ⟨⟨_,c₁,hY⟩,hy₀.weaken c₄⟩
  have h₄ : Priced (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) Z :=
    ⟨⟨_,c₂,hZ.beam hw hY.radius _⟩,hz₀.weaken c₅⟩
  have h₆ : Priced (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) (fun u => Z u * Y u) :=
    ⟨⟨_,c₃,hZ.post hY⟩,(hZ.price hY hy₀ hU).weaken c₆⟩
  let R := primaryRate φ J β
  have hb₀ : 0 ≤ Q := by unfold Q amplitudeSq; positivity
  have hh₀ : 1 ≤ R := by
    unfold R primaryRate; linarith only [Real.sqrt_nonneg (rawScale φ),
      Real.sqrt_nonneg (liftPrice (rawScale φ) J β)]
  have he₀ : 1 ≤ A := by linarith only [h₅]
  have hqr : 1 ≤ A*(R*Real.sqrt Q) := by
    have hr' : 1 ≤ A*Real.sqrt Q := by
      have hh := mul_le_mul_of_nonneg_right he₀ (by positivity : 0 ≤ A*Q)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hb₀]
      nlinarith only [hQ,hh]
    exact hr'.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.sqrt_nonneg Q) hh₀) (zero_le_one.trans he₀))
  have hs₀ : 16*1 ≤ A^5 := by
    rw [mul_one]
    exact h₅.trans (le_self_pow₀ he₀ (by decide))
  have hC₀ := hN hqr hM hM' (show 0 ≤ A^5 by positivity) (by rw [one_mul])
  have hI := identity_spot (j := j) |>.beam hw hY.radius (κ/2)
  have hc' (L : ℝ) (hL : Real.sqrt L ≤ R) : 1*(L*Q) ≤ (R*Real.sqrt Q)^2 := by
    rw [one_mul,mul_pow,Real.sq_sqrt hb₀]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mp hL).2 hb₀
  have h₇ := hC₀.carriers (T₀ := U) l k hI hY hU hw' hk h₂.separate identity_fourth hy₀
    (hc' _ (by unfold R primaryRate;linarith only [Real.sqrt_nonneg (rawScale φ)])) hs₀ c₁
  have h₈ := hC₀.carriers (T₀ := U) l k hI (hZ.beam hw hY.radius (κ/2)) hU hw' hk h₂.separate
    identity_fourth hz₀ (hc' _ (by unfold R primaryRate; linarith only [Real.sqrt_nonneg (liftPrice (rawScale φ) J β)])) hs₀ c₂
  have hh := And.intro (h₂.carriers l k h₃ h₃) (And.intro (h₂.carriers l k h₃ h₄)
    (And.intro (h₂.carriers l k h₃ h₆) (And.intro h₇ h₈)))
  simp only [couple,hY',hZ',← he] at hh
  exact hh

theorem carrier_slopes (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-β*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let M := root N*(beamRate A*amplitudeSq h.data.i a.S h.data.g)/16
    let X := fun l => Slope.vector a l _ h.cube
    ∀ i j : PAM4D.Grid 4, ∀ l k, Trajectory.FirstContact.Outer.Residual.Charged (Seed.product P) (carrierAccount a.S (X l) (X k) i j) M := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := read_ready W φ m hprof B
  have hv : 0 ≤ rawScale φ := by unfold rawScale; positivity
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _
  let d := D+16
  have hd : 16 ≤ d := by unfold d; linarith only [hD]
  have hd' : D ≤ d := by unfold d; linarith
  have hk := half_pos hκ
  have h₀ := Slope.scale_rate hE.le hb hC q.setup.beta (J := J) hv
  filter_upwards [h₁,small_sections q.setup.beta,read_controlled W φ m B J q.beta hJ,
    h₀,resolve 1 (2*d) 5 (show 0 < (κ/2)/4 by positivity),eventually_ge_atTop (1:ℝ)] with A hn hn' ht₀ ha₀ hN h₅
  intro s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' M X
  let r := Real.sqrt (time (-y))
  let a' := h.readTape hj.le hy
  let U := m.restoredTape W φ h.data.i s.grid j
  let Y := liftOp a'
  let Q := amplitudeSq h.data.i a.S h.data.g
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',-⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn h hA hj hy hu hx'
  have ht' := ht₀ h hA hlo hhi hj.le hy hr hm hu hx'
  have hU := m.restoredTape_meas W φ h.data.i s.grid j
  have hY : Beam Y r (beamPrice E (B₀*A) C β) d (κ/2) :=
    hf.lift (by intro R hR x₁ x₂ x₃ hm₁; exact ha ((mul_le_mul_of_nonneg_right hd' hw.le).trans hR) hm₁) hE.le hd hκ
  have hi := h.data.i.positive
  have hp := a.positive
  have hQ : 1 ≤ A*Q := by
    have hu' := (point_scale h.data hu hJ hm).1
    rw [show Q = h.data.g^2*(a.S^2/h.data.i.ε^4) by unfold Q amplitudeSq;ring,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hlo hu'
  have hc := ha₀ hQ (show 0 ≤ a.S/h.data.i.ε^2 by positivity)
    (by rw [div_pow,← pow_mul];exact hx')

  obtain ⟨-,c₁,c₂,c₃⟩ := hc
  let Z := fun l => Slope.vector a' l _ h.cube
  have hZ (l : Fin 4) (z) : Z l (U z) = X l z := h.slope_eq hj.le hy z l
  have hl : D ≤ 2*d := by linarith only [hd,hd']
  have h₂ : Invoice (Seed.product P) U r (2*d) ((κ/2)/4) (A^5) (beamRate A*Q) N (readRadius A) :=
    ⟨hN c₃ hM hM' (by positivity) (by rw [one_mul]),hw',by positivity,hU,
      fun hR hr' => hs hR ((mul_le_mul_of_nonneg_right hl hw.le).trans hr')⟩
  have h₃ (l : Fin 4) : Priced (Seed.product P) U r (2*d) ((κ/2)/4) (A^5) (beamRate A*Q) (Z l) := by
    refine ⟨⟨_,c₁,Slope.beam l h.cube rfl hf hY hk⟩,?_⟩
    refine Illuminated.weaken ?_ c₂
    intro f
    simp_rw [hZ]
    exact Slope.fourth l h.cube ht' (by positivity) (h.slope_bound hj.le hy hA) f
  intro i₀ j₀ l k
  have hh := h₂.carriers i₀ j₀ (h₃ l) (h₃ k)
  simp only [couple,hZ,← he] at hh
  exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotAnglesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoPilotAnglesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}

open scoped ComplexConjugate
open Room
namespace Shot

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

namespace Projection
local notation "ε₀" => torusOperatorMode 1
local notation "ℐ" => PAM4D.Grid 4

private theorem gradient_pair (x y : ℂ) (r s : ℝ) :
    ⟪(Complex.I * (r:ℂ)) * x,(Complex.I * (s:ℂ)) * y⟫_ℂ =
      ((r*s:ℝ):ℂ)*⟪x,y⟫_ℂ := by
  change ⟪(Complex.I * (r:ℂ)) • x,(Complex.I * (s:ℂ)) • y⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,map_mul,Complex.conj_I,
    Complex.conj_ofReal,show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = ((r*s:ℝ):ℂ) by
      rw [Complex.ofReal_mul]
      rw [show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = -Complex.I^2*(r:ℂ)*(s:ℂ) by ring,
        Complex.I_sq,neg_neg,one_mul]]

private theorem parseval_pair (u v : UnitTorusL2) :
    HasSum (fun k : ℐ => ⟪(torusOperatorFourierBasis 1).repr u k,
      (torusOperatorFourierBasis 1).repr v k⟫_ℂ) ⟪u,v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u v]
  exact lp.hasSum_inner _ _

theorem kinetic_pair (b : State) (u v : UnitTorusDomain) :
    ⟪(u:H),kineticJet b v⟫_ℂ =
      ∑ i, ∑ j, ((G b - 1) i j:ℂ) * ⟪unitDomainDerivative i u,unitDomainDerivative j v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  let g := G b - 1
  let d := fun i => unitDomainDerivative i u
  let d' := fun i => unitDomainDerivative i v
  have hg : HasSum (fun k : ℐ =>
      ∑ i, ∑ j, (g i j:ℂ) * ⟪e (d i) k,e (d' j) k⟫_ℂ)
      (∑ i, ∑ j, (g i j:ℂ) * ⟪d i,d' j⟫_ℂ) := by
    exact hasSum_sum (fun i _ => hasSum_sum (fun j _ =>
      (parseval_pair (d i) (d' j)).mul_left (g i j:ℂ)))
  apply (parseval_pair (u:H) (kineticJet b v)).unique
  apply hg.congr_fun
  intro k
  dsimp only [e,d,d']
  simp only [kineticJet_repr,unitDomainDerivative_repr,gradient_pair]
  let x := (torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k
  let y := (torusOperatorFourierBasis 1).repr (v:UnitTorusL2) k
  change ⟪x,((matrixSymbol (G b) k - matrixSymbol 1 k:ℝ):ℂ) • y⟫_ℂ = _
  rw [inner_smul_right,matrixSymbol,matrixSymbol,add_sub_add_left_eq_sub,
    matrixForm,matrixForm,← Finset.sum_sub_distrib,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show g i j = G b i j - (1:KineticMatrix) i j by rfl]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem pilot_deriv (l : ℐ) (i : Fin 4) (z : ℕ → Ω) :
    let a := (c₀)
    let X := Slope.vector a i _ h.cube
    X z (ε₀ l) = (Real.sqrt a.S:ℂ) • unitDomainDerivative i (correctionAt a z l) := by
  intro a X
  rw [show X = Slope.vector a i _ h.cube by rfl,Slope.vector,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply]
  congr 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hs := Outer.Modulation.translated_short a h.cube rfl (a.field z (ε₀ l)) k
  rw [zero_add] at hs
  rw [Slope.kernel,torusFourierMultiplier_repr,unitDomainDerivative_repr,
    correction_eq,Slope.lift_action]
  change _ = _ * (torusOperatorFourierBasis 1).repr
    (a.a.shortGreen a.s (a.field z (ε₀ l))) k
  rw [hs,Slope.slope,mul_assoc]

theorem pilot_pair (l₀ l₁ : ℐ) (i j : Fin 4) (z : ℕ → Ω) :
    let a := (c₀)
    let X := fun l => Slope.vector a l _ h.cube
    Room.carrierAccount a.S (X i) (X j) l₀ l₁ z =
      ⟪unitDomainDerivative i (correctionAt a z l₀),unitDomainDerivative j (correctionAt a z l₁)⟫_ℂ := by
  intro a X
  have hn : (a.S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.positive.ne'
  have hu (k) (l : ℐ) : X k z (ε₀ l) = (Real.sqrt a.S:ℂ) •
      unitDomainDerivative k (correctionAt a z l) := pilot_deriv p h l k z
  rw [Room.carrierAccount,hu,hu,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc (↑(Real.sqrt a.S) : ℂ),← Complex.ofReal_mul,← sq,
    Real.sq_sqrt a.positive.le,inv_mul_cancel_left₀ hn]

theorem pilot_energy (b : State) (i j : ℐ) (z : ℕ → Ω) :
    let a := (c₀)
    let X := fun l => Slope.vector a l _ h.cube
    ⟪(correctionAt a z i:H),kineticJet b (correctionAt a z j)⟫_ℂ =
      ∑ l, ∑ k, ((G b-1) l k:ℂ) * carrierAccount a.S (X l) (X k) i j z := by
  intro a X
  rw [kinetic_pair]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show carrierAccount a.S (X l) (X k) i j z = _ from pilot_pair p h i j l k z]

end Projection

end Shot
end Gauge
end Critical.Shield.Method.Vary

end

