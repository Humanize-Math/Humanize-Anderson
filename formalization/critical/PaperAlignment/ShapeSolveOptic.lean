import Critical.TangentThermalEarly
import PaperAlignment.ShapeChordFull
import Critical.TangentThermalOnset
import PaperAlignment.ShapeSolveRecords

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveOpticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance solveOpticTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1400000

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

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


open Shield.Alarm.OffBall.Collar

theorem variable_speed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} (s : Gauge W φ m B A), ∀ {y : ℝ}, Onset N A θ y →
    ∀ j < s.grid.k, s.grid.t j ≤ Real.exp y ^ 2 →
    (1+amplification m)^j ≤ allowance β A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1+amplification m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (allowance_poly q.beta (startFactor B ^ d) d)
  filter_upwards [eventually_ge_atTop U] with N hn
  intro φ A θ s y p j hj ht
  have hm := amplification_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ Real.exp y ^ 2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
  rw [← pow_mul,mul_comm d j,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ht'.trans (p.ratio s)) d).trans (by
    rw [mul_pow]
    exact hU A (hn.trans p.fit.low))


theorem optic_zones (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) {y : ℝ} {j : ℕ} (p : s.Optic y j), Onset N A θ y → j < s.grid.k →
    h.Activation j (Real.exp (-β*A)) → p.Zones h C (Real.exp y/2) := by
  have hb : 0 < β/4 := div_pos q.beta (by norm_num)
  obtain ⟨C,hC,hc⟩ := Start.regular (Ω := ℕ → Ω) hb
  obtain ⟨F,u,-,hu',hf⟩ := Start.free_tail (Ω := ℕ → Ω) (δ := β/4)
  obtain ⟨V,v,-,hv,hr⟩ := Start.resolved_tail_short (Ω := ℕ → Ω) hb
    (by unfold heatCost;positivity : 0 ≤ heatCost)
  let D := (q.setup.potential+1)*startFactor B
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((zone_fee q.beta C D).and
    ((zone_exp q.beta hu' F).and ((zone_exp q.beta hv V).and
      ((zone_count q.beta q.setup.loss.K).and (small_sections q.setup.beta)))))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (startFactor B),variable_speed W m B] with N hn hl hh hg
  intro φ A θ s w h y j r f hi ha
  have p := f.fit
  have hp := s.pos
  let σ := Real.exp y/2
  have hs : 0 < σ := by unfold σ; positivity
  let b := r.contact h
  have ht : b.S = σ^2 := r.size h
  have hσ : Real.sqrt (radiusTime y) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have ht₀ : s.grid.t j ≤ Real.exp y^2 := by
    have hh := (s.grid.onArc r.bound r.arc).before
    change s.grid.t j ≤ Real.exp (-(-y))^2 at hh
    rwa [neg_neg] at hh
  have ht₁ := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos y).le,ht₀⟩
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩ := hU A (hn.trans p.low)
  have he' : Real.exp y ≤ 1 ∧ 2*Real.pi*Real.exp y ≤ 1 :=
    by
      have hh := (s.grid.onArc r.bound r.arc).short
      change Real.exp (-(-y))^2 ≤ _ at hh
      rw [neg_neg] at hh
      rw [← hσ]
      exact h₈ _ hh
  have hd : σ ≤ Real.exp y := half_le_self (Real.exp_pos _).le
  have he : σ ≤ 1 ∧ 2*Real.pi*σ ≤ 1 := ⟨hd.trans he'.1,
    (mul_le_mul_of_nonneg_left hd (by positivity)).trans he'.2⟩
  have hy := hc b (ht.le.trans (pow_le_one₀ hs.le he.1))
  have hR : b.S*s.reserve ≤ D*A := by
    rw [reserve,ht,show σ^2*((q.setup.potential+1)/s.startTime) =
      (q.setup.potential+1)*(σ^2/s.startTime) by ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hd 2) s.startTime_pos.le).trans (f.ratio s))
      (by linarith only [q.setup.bound])).trans_eq (mul_assoc _ _ _).symm
  have hD := nonneg_of_mul_nonneg_left ((mul_nonneg b.positive.le
    (reserve_nn s)).trans hR) hp
  have hA := f.cover s (hl.trans p.low) (hh.trans p.low)
  have hq := h₇ ((Nat.cast_le.mpr hi.le).trans s.grid.count)
  have hh' : (allowance β A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have hh₀ : 0 ≤ (allowance β A)⁻¹ := inv_nonneg.mpr (zero_le_one.trans h₁)
  refine ⟨hy,hp,h₁,hD,hR,h₂,h₃,h₄,hg s f j hi ht₀,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨Z,hZ,hz,he'⟩ := h.sparse_sheet hi.le ha (Real.exp_pos _).le
      (by positivity : 0 < A^4) hA ht₁ x
    refine ⟨Z,hZ,hz.trans (hq.trans ?_),he'⟩
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hh₀ hh' (by decide)
  · intro f x
    obtain ⟨Z,hZ,hz,he'⟩ := h.sparse_velocity f hi.le ha (Real.exp_pos _).le
      (by positivity : 0 < A^4) hA ht₁ x
    exact ⟨Z,hZ,hz.trans hq,he'⟩
  · intro x z
    exact ⟨hy.free x,(hf hs he.1 he.2 h.cube b rfl ht x (A^2)).trans
      (h₅.trans (pow_le_of_le_one hh₀ hh' (by decide)))⟩
  · intro x z
    have hz : Decay.Prepared (b.b.V z) (2*σ) heatCost := by
      rw [show 2*σ = Real.exp y by unfold σ; ring]
      exact h.prior_prepared r.bound r.arc (Real.exp_pos y) (by
        change Real.exp (-(-y))^2 = _
        rw [neg_neg]) z
    exact ⟨hy.actual x z,(hr hs he.1 he.2 h.cube b rfl ht z
      hz x (A^2)).trans h₆⟩


open TwoLoop.Return.FinitePart

structure ChordFlight {A y : ℝ} {j : ℕ} {w : Input} {s : Gauge W φ m B A}
    (p : s.Optic y j) (h : s.Room w) (ψ ρ : UnitTorusMollifier) (C R σ t : ℝ) : Prop where
  zones : p.Zones h C σ
  trial : Start.Trial (ν₁) (h.safe j) (p.contact h)
    (h.fresh φ) (h.earlier j) R h.data.g (t^4)
  slope : Start.Source (ν₁) (h.safe j) (p.contact h)
    (shapeSource ψ ρ (Seed.copy W 0) h.data.i h.data.g) R h.data.g (t^4) (h.data.g/t^2)
  time : (p.contact h).S = σ^2
  cutoff : Real.exp (-(A+2)) < h.data.i.ε
  payment : R*t^4 ≤ allowance β A
  cost : h.data.g^2*(t^4)^3 ≤ h.data.g/t^2
  unit : 1 ≤ t
  rate : 1/A ≤ h.data.g/t^2
  length : 1 ≤ A

theorem chord_flight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ C R : ℝ, 1 ≤ C ∧ C ≤ R ∧ ∀ᶠ N in atTop, ∀ {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {A θ : ℝ} {s : Gauge W (segment φ ψ u hu) m B A} {w : Input}
    (h : s.Room w) {y : ℝ} {j : ℕ} (p : s.Optic y j), Onset N A θ y → j < s.grid.k →
    w ∈ Plate β J A → h.Activation j (Real.exp (-β*A)) →
      p.ChordFlight h φ ψ C R (Real.exp y/2) (root N/2) ∧
        Small (root N) h.data.g (stretch N A θ (-w.1)) := by
  obtain ⟨C,hC,hc⟩ := optic_zones W m B
  obtain ⟨R,hR,hr⟩ := segment_uniform φ ψ (Seed.copy W 0) C
  obtain ⟨U,hU⟩ := eventually_atTop.mp (allowance_poly q.beta R 1)
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [hc,eventually_ge_atTop U,eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(max φ.radius ψ.radius+3)),grows.eventually (eventually_ge_atTop (4*|J|)),
    grows.eventually (eventually_ge_atTop (32:ℝ)),grows.eventually (eventually_ge_atTop
    (Real.exp 1))] with N h₁ hn hN hφ hJ h₅ h₆
  intro u hu A θ s w h y j r f hi' hp ha
  have p := f.fit
  have hz := h₁ h r f hi' ha
  obtain ⟨hg,hg',hg''⟩ := h.plate_strength hp p
  have hL : h.data.i.length = -w.1 := h.data.size.length
  have hL₁ : 1 ≤ h.data.i.length := ((p.positive.le.trans p.low).trans hp.1).trans_eq hL.symm
  have hL₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [hN.trans p.low,hp.1,hL,Real.add_one_le_exp h.data.i.length]
  have hL₃ := Charge.point_clear (segment φ ψ u hu) ((hφ.trans p.low).trans hp.1) h.data
  obtain ⟨hL₀,hL'⟩ := Plate.limits hp s.pos.le
  let v := r.contact h
  let t := root N/2
  let σ := Real.exp y/2
  let ℓ := σ/Real.exp (-(-w.1))
  have hs : 0 < σ := by unfold σ; positivity
  have ht : v.S = σ^2 := r.size h
  have hi : Real.exp (-(A+2)) < h.data.i.ε := by
    rw [Room.data,record_scale,Real.exp_lt_exp]
    linarith only [hL']
  have hσ : (h.data.i.ε*ℓ)^2 = v.S := by
    rw [ht,show h.data.i.ε = _ from record_scale h.pos w.2.1]
    unfold ℓ
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hfull : Small (root N) h.data.g (stretch N A θ (-w.1)) :=
    Tangent.Origin.small p hL₀ hL' (by linarith only [h₅]) h₆ h.data.g_positive
      ((mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans ((le_div_iff₀ s.pos).mp hg'))
  obtain ⟨hs₀,hℓ⟩ := f.stretch_small h₅ hfull hL₀ hL'
  refine ⟨?_,hfull⟩
  have he : v.S ≤ 1 := by
    have hm := h.observation_time r.bound r.arc
    exact (Aperture.half_size (h.contact r.bound r.arc)).le.trans
      (by linarith only [hm])
  obtain ⟨h₈,h₉⟩ := stretch_ratios h.data.i.positive hs₀ hℓ hσ
  obtain ⟨hg₁,hg₂,hg₃⟩ := stretch_rates hs₀ s.pos hg
  obtain ⟨hh,hj⟩ := hr (E := h.safe j) hL₁ hL₂ hL₃ hs₀.positive
    (hg''.trans (by norm_num)) he h₈ hz.regular (zero_lt_one.trans_le hs₀.unit) h₉
  have hf := hC.trans hR
  have h₀ : 1/A ≤ h.data.g := hg₃.trans
    (div_le_self h.data.g_positive.le (one_le_pow₀ hs₀.unit))
  refine ⟨hz,⟨hz.regular.relax hR,he,hs₀.positive,one_le_pow₀ hs₀.unit,hg₁,hh hu,
    fun x => ((hz.before x).1.less h₀),fun x => ((hz.before x).2.less h₀),
    r.initial_bound h (r.stretch_center h hs₀ hf h₈ (by linarith only [hJ]) hp)⟩,hj,ht,hi,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := hfull.unit; positivity)
      (half_le_self (zero_le_one.trans hfull.unit)) 4) (zero_le_one.trans hf)).trans
        (stretch_weight p (zero_le_one.trans hf) ?_),hg₂,hs₀.unit,hg₃,p.positive.le.trans p.low⟩
  simpa only [pow_one] using hU A (hn.trans p.low)

theorem chord_speed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} (s : Gauge W φ m B A), ∀ {y : ℝ}, Onset N A θ y →
    ∀ j < s.grid.k, s.grid.t j ≤ Real.exp y ^ 2 →
    (1+chordGain m)^j ≤ allowance β A := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (1+chordGain m)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (allowance_poly q.beta (startFactor B ^ d) d)
  filter_upwards [eventually_ge_atTop U] with N hn
  intro φ A θ s y p j hj ht
  have hm := chordGain_nonneg m
  have h₀ := q.setup.ratio
  have ht' : (1+q.setup.g)^j ≤ Real.exp y ^ 2 / s.startTime := by
    rw [le_div_iff₀ s.startTime_pos,mul_comm,← power_prefix s hj]
    exact ht
  refine (pow_le_pow_left₀ (by positivity) hd.le j).trans ?_
  rw [← pow_mul,mul_comm d j,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ht'.trans (p.ratio s)) d).trans (by
    rw [mul_pow]
    exact hU A (hn.trans p.fit.low))


structure ChordArea (p : s.Optic y j) (h : s.Room w) (σ : ℝ) : Prop where
  speed : (1+chordGain m)^j ≤ X₀
  support : ∀ (v : Input) (D : (ℕ → Ω) → Op),
    Remote (ν₁) (h.chordEarlier j v D) 256 ((X₀⁻¹)^3) (A^2*σ)

theorem chord_area (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) {y : ℝ} {j : ℕ} (p : s.Optic y j), Onset N A θ y → j < s.grid.k →
    h.Activation j (Real.exp (-β*A)) → p.ChordArea h (Real.exp y/2) := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (zone_count q.beta q.setup.loss.K)
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (startFactor B),chord_speed W m B] with N hn hl hh hg
  intro φ A θ s w h y j r f hi ha
  have p := f.fit
  have hp := s.pos
  have ht₀ : s.grid.t j ≤ Real.exp y^2 := by
    have hh := (s.grid.onArc r.bound r.arc).before
    change s.grid.t j ≤ Real.exp (-(-y))^2 at hh
    rwa [neg_neg] at hh
  have ht₁ := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos y).le,ht₀⟩
  have hA := f.cover s (hl.trans p.low) (hh.trans p.low)
  have hq := hU A (hn.trans p.low) ((Nat.cast_le.mpr hi.le).trans s.grid.count)
  refine ⟨hg s f j hi ht₀,?_⟩
  intro v D x
  obtain ⟨Z,hZ,hz,he⟩ := h.sparse_chord v D hi.le ha (Real.exp_pos _).le
    (by positivity : 0 < A^4) hA ht₁ x
  exact ⟨Z,hZ,hz.trans hq,he⟩

end Optic
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Optic
open Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveOpticControl : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
open Tangent Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Room Outer RollingNoise.Six Outer.Residual.Touch
open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P

variable {A y C R σ t : ℝ} {w : Input} {s : Gauge W φ m B A}
  {j : ℕ} {p : s.Optic y j} {h : s.Room w} {ψ ρ : UnitTorusMollifier}
local notation "c₀" => p.contact h
local notation "E₀" => h.safe j
local notation "Op" => UnitTorusOperator


local notation "X₀" => allowance β A
local notation "k₀" => j
variable {Y : ℝ} {D : (ℕ → Ω) → Op} {v : Input}
theorem ChordArea.chord_weight (d : p.ChordArea h σ) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖D z‖) (X₀*Y)) :
    Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.chordEarlier (k₀) v D z‖) (4*X₀^2*Y) := by
  have hx := zero_le_one.trans r.big
  have hs := (c₀).positive
  have hk' : Major (ν₁) (E₀) 256 (fun z => (c₀).S*max (‖v.2.1.2.2‖*s.reserve) ‖D z‖) (X₀*Y+X₀*Y) := by
    refine ((Major.fixed (by decide : 0 < 256) (mul_nonneg hx hy)).add hk).mono le_rfl
      (.of_forall fun z => ?_)
    rw [mul_max_of_nonneg _ _ hs.le]
    refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg hx hy))
    rw [mul_left_comm,mul_comm ‖_‖]
    exact (mul_le_mul (r.reserve.trans r.budget) hv (norm_nonneg _) hx).trans
      (le_add_of_nonneg_right (by positivity))
  refine (hk'.scale (by positivity : 0 ≤ 2*X₀)).mono (le_of_eq (by ring)) ?_
  refine .of_forall fun z => ?_
  refine (mul_le_mul_of_nonneg_left (h.chord_speed_extra p.bound v z D) hs.le).trans ?_
  have hd : 0 ≤ max (‖v.2.1.2.2‖*s.reserve) ‖D z‖ := (norm_nonneg _).trans (le_max_right _ _)
  rw [mul_left_comm (c₀).S]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d.speed (by norm_num))
    (mul_nonneg hs.le hd)

theorem ChordArea.chord_test (d : p.ChordArea h σ) (r : p.Zones h C σ)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖D z‖) (X₀*Y)) :
    Start.Test (ν₁) (E₀) (c₀) (h.chordEarlier (k₀) v D) (1/A*Y) := by
  have hc := zero_le_one.trans r.regular.big
  have hx := zero_le_one.trans r.big
  have hu := pow_nonneg (inv_nonneg.mpr hx) 3
  intro x x'
  refine ((d.support v D).paid hu hc hu (d.chord_weight r hy hv hk) r.actual
    r.regular x x').less ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right r.derivative hy)


theorem ChordFlight.budget (r : p.ChordFlight h ψ ρ C R σ t)
    (v : Input) (l : ℝ) :
    Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.shapeJet ψ ρ v l z‖)
      (X₀ * chordCost (c₀).S h.data.g v l) := by
  have hs := (c₀).positive
  have hg := h.data.g_positive
  have hg' : (h.data.g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hg₀ : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have hu := zero_le_one.trans r.zones.big
  have hc := Major.fixed (P:=ν₁) (E:=E₀) (by decide : 0 < 256)
    (abs_nonneg ((c₀).S*v.2.1.1))
  have hk := ((r.trial.source.operator.lower (by decide : 256 ≤ 512)).less r.payment).scale
    (abs_nonneg (v.2.1.2.1/h.data.g))
  have hl := ((r.slope.operator.lower (by decide : 256 ≤ 512)).less r.payment).scale
    (abs_nonneg l)
  refine ((hc.add hk).add hl).mono ?_ (.of_forall fun z => ?_)
  · unfold chordCost
    rw [mul_add,mul_add,mul_add,mul_comm (allowance β A) |l|,
      mul_comm (allowance β A) |v.2.1.2.1/h.data.g|]
    exact add_le_add (add_le_add
      ((le_mul_of_one_le_left (abs_nonneg _) r.zones.big).trans
        (le_add_of_nonneg_left (mul_nonneg hu (norm_nonneg _)))) le_rfl) le_rfl
  have hev : v.2.1.2.1 • multiplication (h.noise z) =
      (v.2.1.2.1/h.data.g) • h.fresh φ z := by
    rw [scalar_swap,scalar_swap (v.2.1.2.1/h.data.g),fresh,freeNoise,← mul_smul,
      Complex.ofReal_div,div_mul_cancel₀ _ hg']
    rfl
  rw [shapeJet,map_sub,multiplication_one,map_smul,hev,← hg₀]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left
        (norm_smul_le (v.2.1.1:ℂ) (1:Op)) hs.le).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le) hs.le
    · refine (mul_le_mul_of_nonneg_left
        (norm_smul_le (v.2.1.2.1/h.data.g) (h.fresh φ z)) hs.le).trans_eq ?_
      rw [Real.norm_eq_abs,mul_left_comm]
  · refine (mul_le_mul_of_nonneg_left
      (norm_smul_le l (shapeSource ψ ρ (Seed.copy W 0) h.data.i h.data.g z)) hs.le).trans_eq ?_
    rw [Real.norm_eq_abs,mul_left_comm]


theorem ChordFlight.test (r : p.ChordFlight h ψ ρ C R σ t) (v : Input) (l : ℝ) :
    Start.Test (ν₁) (E₀) (c₀) (h.shapeJet ψ ρ v l)
      (|(c₀).S*v.2.1.1| * (R*R) + |v.2.1.2.1| * Start.pairPrice R R +
        |l| * (Start.pairPrice R R*(h.data.g/t^2))) := by
  have hc := zero_le_one.trans r.trial.regular.big
  have hs := (c₀).positive
  have hg := h.data.g_positive
  have hy : h.data.g/t^2 ≤ h.data.g := div_le_self hg.le (one_le_pow₀ r.unit)
  have ha : Start.Test (ν₁) (E₀) (c₀) (fun _ => (((c₀).S:ℂ)⁻¹ • (1:Op))) (R*R) :=
    r.trial.regular.scalar
  have hb : Start.Test (ν₁) (E₀) (c₀) (h.fresh φ) (Start.pairPrice R R*h.data.g) :=
    r.trial.pair r.trial.source hc (r.cost.trans hy)
  have hd : Start.Test (ν₁) (E₀) (c₀)
      (shapeSource ψ ρ (Seed.copy W 0) h.data.i h.data.g) (Start.pairPrice R R*(h.data.g/t^2)) :=
    r.trial.pair r.slope hc r.cost
  have ht := ((ha.shape_scale ((c₀).S*v.2.1.1)).add
    (hb.shape_scale (-(v.2.1.2.1/h.data.g)))).add (hd.shape_scale (-l))
  have hs' : ((c₀).S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hg' : (h.data.g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hg₀ : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  rw [abs_neg,abs_neg,abs_div,abs_of_pos hg,
    show |v.2.1.2.1| / h.data.g * (Start.pairPrice R R*h.data.g) =
      |v.2.1.2.1| * Start.pairPrice R R by field_simp; ring] at ht
  refine ht.congr (.of_forall fun z => Or.inl ?_)
  dsimp only [Pi.add_apply]
  rw [shapeJet,map_sub,multiplication_one,map_smul,
    neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg,←hg₀]
  have hm : ((c₀).S*v.2.1.1) • (((c₀).S:ℂ)⁻¹ • (1:Op)) = (v.2.1.1:ℂ) • (1:Op) := by
    rw [scalar_swap,Complex.ofReal_mul,← mul_smul,mul_comm ((c₀).S:ℂ),mul_inv_cancel_right₀ hs']
  rw [hm,scalar_swap,scalar_swap (v.2.1.2.1/h.data.g),fresh,freeNoise,← mul_smul,
    Complex.ofReal_div,div_mul_cancel₀ _ hg']
  rfl


def shapeResponse (p : s.Optic y j) (h : s.Room w)
    (ψ ρ : UnitTorusMollifier) (v : Input) (l : ℝ) :=
  fun z => sandwich (p.contact h) z v.2.1 (h.velocity v z (h.shapeJet ψ ρ v l z) j)

theorem ChordFlight.responses (r : p.ChordFlight h ψ ρ C R σ t)
    (d : p.ChordArea h σ) (v : Input) (l : ℝ) :
    Start.Paired (ν₁) (E₀) (c₀) (p.shapeResponse h ψ ρ v l)
      (4*(graphPrice R*‖kinetic v.2.1‖ + (|(c₀).S*v.2.1.1| * (R*R)
        + |v.2.1.2.1| * Start.pairPrice R R + |l| * (Start.pairPrice R R*(h.data.g/t^2))
        + 1/A*chordCost (c₀).S h.data.g v l))) := by
  have hc := chordCost_kinetic (c₀).S h.data.g v l
  have hd := d.chord_test r.zones ((norm_nonneg _).trans hc) hc (r.budget v l)
  refine r.trial.paired v.2.1 (((r.test v l).add hd).congr ?_)
  exact .of_forall fun z => Or.inl (h.chord_split (k₀) v (h.shapeJet ψ ρ v l) z)

theorem ChordFlight.response_bound (r : p.ChordFlight h ψ ρ C R σ t)
    (d : p.ChordArea h σ) (v : Input) (l : ℝ) :
    Start.Paired (ν₁) (E₀) (c₀) (p.shapeResponse h ψ ρ v l)
      (4*((graphPrice R+1)*‖kinetic v.2.1‖ + (|(c₀).S*v.2.1.1| * (R*R+1)
        + |v.2.1.2.1| * (Start.pairPrice R R+1) + |l| * ((Start.pairPrice R R+1)*(h.data.g/t^2))))) := by
  refine (r.responses d v l).less ?_
  have h₀ : 1/A ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one r.length
  have hg := h.data.g_positive
  have h₁ := r.rate.trans (div_le_self hg.le (one_le_pow₀ (n:=2) r.unit))
  have hₐ := mul_le_mul_of_nonneg_right h₀ (norm_nonneg v.2.1.2.2)
  have hₘ := mul_le_mul_of_nonneg_right h₀ (abs_nonneg ((c₀).S*v.2.1.1))
  have hₗ := mul_le_mul_of_nonneg_right r.rate (abs_nonneg l)
  have hᵥ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (v.2.1.2.1/h.data.g))
  rw [abs_div,abs_of_pos hg,mul_div_cancel₀ _ hg.ne'] at hᵥ
  unfold chordCost
  rw [abs_div,abs_of_pos hg]
  rw [show kinetic v.2.1 = v.2.1.2.2 from rfl]
  linarith only [hₐ,hₘ,hₗ,hᵥ]



end Critical.Shield.Method.Vary.Gauge.Optic
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveApertureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance solveApertureTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1400000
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


open Tangent.Even
open Shot.Thermal
local notation "Bloc" => Tangent.Match.Velocity MatrixData
variable {X : Bloc} {p h} {t : ℝ}

variable {jet : (ℕ → Ω) → Op}
def DirectionPaid (p : s.Optic y j) (h : s.Room w) (v : Input) (D : (ℕ → Ω) → Op) (K : ℝ) :=
  Start.Paired (ν₁) (h.safe j) (p.contact h)
    (fun z => sandwich (p.contact h) z v.2.1 (D z)) K

theorem DirectionPaid.charged (r : p.DirectionPaid h v jet K)
    (hw : AEStronglyMeasurable jet ((ν₀).restrict (h.safe j))) :
    ∃ V : (ℕ → Ω) → Op, StronglyMeasurable V ∧ V =ᵐ[((ν₀).restrict (h.safe j))] (fun z => sandwich (c₀) z v.2.1 (jet z)) ∧
      ∀ u : UnitTorus × UnitTorus,
      Tangent.Even.Bound (((ν₀).restrict (h.safe j))) 128 (fun z => (c₀).S^3 *
        ‖physicalHeatSmoothedKernel (warm_pos (c₀).positive) (V z) u‖) K := by
  have hb : StronglyMeasurable (c₀).b.V := by
    have he : s.potentialAt j w = (c₀).b.V := funext fun z => h.potential j z
    rw [← he]
    exact s.potential_meas j w
  have hg := green_meas (c₀) hb
  have hi := insertion_meas (c₀) hb v.2.1
  have ht := hw
  let F z := sandwich (c₀) z v.2.1 (jet z)
  let T := F
  have hm : AEStronglyMeasurable T (((ν₀).restrict (h.safe j))) := (hg.aestronglyMeasurable.mul
    (hi.aestronglyMeasurable.add (ht.mul hg.aestronglyMeasurable))).const_smul
      ((-((c₀).base^2)⁻¹:ℝ):ℂ)
  let V := hm.mk T
  have hv : V =ᵐ[((ν₀).restrict (h.safe j))] F := hm.ae_eq_mk.symm
  refine ⟨V,hm.stronglyMeasurable_mk,hv,?_⟩
  intro u
  let hs := warm_pos (c₀).positive
  have he : Continuous (fun U : Op => (c₀).S^3 * ‖physicalHeatSmoothedKernel hs U u‖) :=
    continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm
  have hu := r u.1 u.2
  refine ⟨hu.1,(he.comp_stronglyMeasurable hm.stronglyMeasurable_mk).aestronglyMeasurable,?_⟩
  have hf : (fun z => (c₀).S^3 * ‖physicalHeatSmoothedKernel hs (V z) u‖)
      =ᵐ[((ν₀).restrict (h.safe j))] fun z => ‖Start.entry (c₀) F u.1 u.2 z‖ := by
    filter_upwards [hv] with z hz
    rw [hz,Start.entry,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (c₀).positive.le _)]
    rfl
  rw [eLpNorm_congr_ae hf,eLpNorm_norm]
  exact hu.close

theorem DirectionPaid.unit (r : p.DirectionPaid h v jet K) : 0 ≤ K := (r 0 0).1

theorem DirectionPaid.pair (r : p.DirectionPaid h v jet K) (hw : AEStronglyMeasurable jet ((ν₀).restrict (h.safe j)))
    {κ d D : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hu : d ≤ 1) (hD : 0 ≤ D)
    {F G : (ℕ → Ω) → H} {x x' : UnitTorus}
    (hF : ∀ᵐ z ∂(((ν₀).restrict (h.safe j))), Board.LocalLeg (warm_pos (c₀).positive) (F z) x d κ D)
    (hG : ∀ᵐ z ∂(((ν₀).restrict (h.safe j))), Board.LocalLeg (warm_pos (c₀).positive) (G z) x' d κ D) :
    Capped (((ν₀).restrict (h.safe j))) 128 (fun z => (((c₀).S^3:ℝ):ℂ)*⟪F z,sandwich (c₀) z v.2.1 (jet z) (G z)⟫_ℂ)
      ((D*D)*(radialCost hκ * d^4*K)) := by
  obtain ⟨V,hV,hv,hb⟩ := r.charged hw
  refine random_pair (warm_pos (c₀).positive) (by decide : (64:ℕ) ≠ 0) hV (pow_nonneg (c₀).positive.le 3)
    r.unit hb hκ hd hu x x' hD hD ?_
  filter_upwards [hF,hG,hv] with z hf hg he
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨f,g,hf,hg,?_⟩
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (c₀).positive.le _),
    he,hf',hg']


variable (p h)
local notation "PT" => UnitTorus × UnitTorus
def rawDirection (v : Input) (jet : (ℕ → Ω) → Op) (u : PT) (z : ℕ → Ω) :=
  let a := h.contact p.bound p.arc
  (-⟪a.G z (markedSource a u.1),
    (insertion a z v.2.1 + (jet z)*a.G z) (markedSource a u.2)⟫_ℂ)

theorem rawDirection_eq (v : Input) (jet : (ℕ → Ω) → Op) (u : PT) (z : ℕ → Ω) :
    let a := Aperture.full (h.contact p.bound p.arc)
    p.rawDirection h v jet u z =
      (((c₀).base^2:ℝ):ℂ)*⟪cooled a (c₀) u.1 z,
        sandwich (c₀) z v.2.1 (jet z) (cooled a (c₀) u.2 z)⟫_ℂ :=
  Aperture.reduce (h.contact p.bound p.arc) z v.2.1
    jet u

theorem raw_direction_price (hd : 0 < β) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
      {A B y K : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}
      (p : s.Optic y j) (h : s.Room w) {v : Input} {jet : (ℕ → Ω) → Op}, Alarm.Thermal.Slender y →
      AEStronglyMeasurable jet ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe j)) → p.DirectionPaid h v jet K → ∀ u : PT,
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe j)) 128 (p.rawDirection h v jet u)
          (B₀*K/(radiusTime y)^3) := by
  obtain ⟨C,κ,hC,hκ,hf⟩ := Shot.cooled_price (div_pos hd (by norm_num : (0:ℝ)<4))
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨1024*C^2*radialCost hκ,
    mul_nonneg (by positivity) (radialCost_nn hκ),?_⟩
  intro Ω _ P W φ q m A B y K w s j p h v jet hs hw ht u
  let a := Aperture.full (h.contact p.bound p.arc)
  let b := p.contact h
  have ha : Alarm.Thermal.Slender (-a.s) := by
    change Alarm.Thermal.Slender (-(-y))
    rwa [neg_neg]
  have hw' : Real.exp (-a.s) = Real.exp y := by
    change Real.exp (-(-y)) = _
    rw [neg_neg]
  have hy : a.S = radiusTime y := by
    change RealAxis.HeatSymbol.time (-y) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have he : b.S = a.S/4 := Aperture.half_size _
  have hv := b.positive
  have hh (x : UnitTorus) (z : ℕ → Ω) :
      Board.LocalLeg (warm_pos b.positive) (cooled a b x z) x (Real.exp y) κ (C/b.S^2) := by
    rw [← hw']
    exact hf a b h.cube rfl rfl ha (by rw [he]; linarith) z
      (h.prior_prepared p.bound p.arc (Real.exp_pos _) rfl z) x
  have hD : 0 ≤ C/b.S^2 := by positivity
  have hz := ht.pair hw (F := cooled a b u.1) (G := cooled a b u.2)
    hκ (Real.exp_pos y) hs.1 hD (.of_forall (hh u.1)) (.of_forall (hh u.2))
  have hb : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  refine (hz.weighted (g := p.rawDirection h v jet u) (inv_nonneg.mpr hv.le) ?_).mono ?_
  · filter_upwards with z
    have eq := p.rawDirection_eq h v jet u z
    dsimp only at eq
    rw [eq]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg b.positive.le _),
        ← mul_assoc,show b.S⁻¹*b.S^3 = b.S^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change b.S⁻¹*(C/b.S^2*(C/b.S^2)*(radialCost hκ*Real.exp y^4*K)) ≤ _
    rw [he,hy]
    unfold radiusTime
    exact le_of_eq (by field_simp; ring)

end Optic
end Gauge
end Critical.Shield.Method.Vary
