import PaperAlignment.PowerPeakTail
import PaperAlignment.PowerPeakVariation
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
local notation "PT" => UnitTorus × UnitTorus

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cover_peak {r δ τ : ℝ} (a : Contact (ℕ → Ω) β)
    (hD : 0 < D) (hr : 0 < r) (hu : r ≤ 1) (hp : 0 < δ) (hd : δ ≤ 1)
    (ht : 0 ≤ τ) (hv : ∀ (p p' : PT),
      dist p.1 p'.1 ≤ δ*r → dist p.2 p'.2 ≤ δ*r → ∀ z,
      entrySizeRatio a p r z ≤ entrySizeRatio a p' r z + d/2)
    (hs : ∀ (p : PT), (ν₀).real {z | d/2 < entrySizeRatio a p r z} ≤ τ)
    (x : UnitTorus) :
    (ν₀).real {z | Hot a z x r D d} ≤ (2*((D+δ)/δ)+1)^8 * τ := by
  classical
  have hw : 0 < δ*r := by positivity
  obtain ⟨p⟩ := Seed.cover hw
  let R := (D+δ)/δ
  let I₀ := Finset.univ.filter (fun i : Fin p.n => x ∈ Metric.ball (p.center i) (R*(δ*r)))
  let E (i j : Fin p.n) := {z | d/2 < entrySizeRatio a (p.center i,p.center j) r z}
  have hI : (I₀.card:ℝ) ≤ (2*R+1)^4 := by
    have hh := p.overlap hw (mul_le_one₀ hd hr.le hu)
      (by unfold R; positivity : 0 < R) x
    simp only [Set.indicator,Finset.sum_boole] at hh
    exact hh
  have near (u : UnitTorus) (h : dist u x < D*r) : p.label u ∈ I₀ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [Metric.mem_ball,show R*(δ*r) = D*r+δ*r by unfold R;field_simp;ring]
    exact (dist_triangle _ u _).trans_lt
      (add_lt_add_of_lt_of_le ((dist_comm _ _).trans_lt h) (p.near _))
  have sub : {z | Hot a z x r D d} ⊆ ⋃ i ∈ I₀, ⋃ j ∈ I₀, E i j := by
    rintro z ⟨u,h₁,h₂,h₃⟩
    refine Set.mem_biUnion (near _ h₁) (Set.mem_biUnion (near _ h₂) ?_)
    have hx := hv u (p.center (p.label u.1),p.center (p.label u.2)) (p.near _) (p.near _) z
    change d < entrySizeRatio a u r z at h₃
    unfold E
    simp only [Set.mem_setOf_eq]
    linarith only [h₃,hx]
  refine (measureReal_mono sub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => (measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum (fun j _ => hs (p.center i,p.center j))))).trans ?_
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hI 2) ht).trans_eq
    (by rw [←pow_mul])
end Critical.Shield.Method.Vary.Gauge.Room
end

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial.PulsePeak
open Spatial.Deep (Depth depth_pos)
variable [HeatRatio] [StandardBorelSpace Ω] [Nonempty Ω]
variable {rates : Contact.Rates} {e : TailRange} {ζ₀ : Depth}
variable {κ d D : ℝ} {x : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board.Green
local notation "PT" => UnitTorus × UnitTorus

theorem finite_hot_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hM : 0 < M) (hJ : 0 ≤ J)
    (hD : 0 < D) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {R T : ℝ},
      Trajectory.Body.Safe β J A x → Inward (s.sample x) P R T →
      Through (s.sample x) P (-β*A) R →
      ∀ {j : ℕ} {t : ℝ} (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j),
      Real.exp t^2 ≤ M*s.startTime → ∀ p : UnitTorus,
      (ν₀).real {z | Hot (h.contact hj.le ht) z p (Real.exp t) D d}
        ≤ Real.exp (-c*A) := by
  obtain ⟨c,hc,he⟩ := finite_peak_price W φ m B hM hJ (half_pos hd)
  let δ := min 1 (d/2/(|movingSize q M|+1))
  have hp : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := min_le_left _ _
  have hx : movingSize q M *δ ≤ d/2 := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      hp.le).trans ?_
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  let b := δ*Real.sqrt heatRatio
  have hσ := heatRatio_pos
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := mul_le_one₀ hu (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr
    ⟨zero_le_one,heatRatio_le.trans (by norm_num)⟩)
  have hl := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hc))
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [he,hl.eventually (eventually_ge_atTop ((2*((D+b)/b)+1)^8))] with A hh ha
  intro s x h R T hx' hi ht j t hj hy hτ p
  have hy' : Real.exp t ≤ 1 := by
    have hu' := h.shot_unit hj hy
    rw [h.true_arc_time hj.le hy] at hu'
    nlinarith
  refine (cover_peak _ hD (Real.exp_pos t) hy' hb hb' (Real.exp_pos _).le ?_
    (hh h hx' hi ht hj hy hτ) p).trans ?_
  swap
  · refine (mul_le_mul_of_nonneg_right
      (show (2*((D+b)/b)+1)^8 ≤ Real.exp (c/2*A) from ha) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1;ring
  intro e e' h₁ h₂ z
  exact (h.moving_size hj hy hM hτ hu e e' h₁ h₂ z).trans (add_le_add le_rfl hx)
end Critical.Shield.Method.Vary.Gauge.Room
end
