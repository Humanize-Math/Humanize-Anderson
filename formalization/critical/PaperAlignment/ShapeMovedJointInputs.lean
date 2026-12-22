import PaperAlignment.ShapeMovedJoint
import Critical.TangentQuarticPrefix
import Critical.TangentQuarticPrice
import Critical.TangentQuarticNet
import Critical.TangentQuarticMoment
import Critical.ContactEighthRange
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance movedFlags_shapeMovedFlagsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movedFlags_shapeMovedFlagsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Reset Method.MeanPath Alarm.OffBall.Source
variable {e : TailRange} {rates : Contact.Rates}

variable {cap : ℝ}
open TwoLoop.Return.FinitePart (segment)
open Alarm.Mass Deep

theorem segment_prefix_points (h : SegmentPeelControl W₀ φ ψ q m L B J cap rates e) :
    ∃ e' : TailRange, ∀ K > 0, ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {a : Course (Space Ω) m} {t : ℝ} {j i : ℕ},
      a.i.length = M → AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      priorSafe a P j → nearCap a P (cap*a.i.variance)
        (coupling a.i.strength a.i.ε) j t → a.τ ≤ quarterTime t i →
      ∀ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y →
      SmallPoints (supply P) y.field y.eighth (stepRadius t i) M
        (roughThreshold e'.f M 4) e'.z K e'.c := by
  obtain ⟨e',h'⟩ := h.prefix
  refine ⟨e',fun K hK => ?_⟩
  filter_upwards [h' K hK] with M hm
  intro tₛ htₛ a t j i hM ha hf hp hn hi y hy
  subst M
  obtain ⟨hx,hr⟩ := age_arc hf hi
  have hk := last_le a.r j (stepRadius t i^2)
  have hc := MeanPath.earlier hn hk hx hr
  exact thaw (step_pos _ _) (hm htₛ a rfl ha _ (hk.trans hf.bound) _ hx hc
    (fun l hl => hp l (hl.trans_le hk))).2 hy

theorem segment_rare_peaks (h : SegmentPeelControl W₀ φ ψ q m L B J cap rates e) (hσ : 0 < σ) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {t : ℝ} {j i : ℕ},
      a.i.length = M → AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      priorSafe a P j → nearCap a P (cap*a.i.variance)
        (coupling a.i.strength a.i.ε) j t → a.τ ≤ quarterTime t i →
      ∀ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y →
      ∀ x : UnitTorus, (supply P).real {z | Peak (y.rawKernel (le_refl (1/4:ℝ)) z) x
        (stepRadius t i) (M^2) (crossing M σ/4)} ≤ 1/M^11 := by
  obtain ⟨e',h'⟩ := segment_prefix_points h
  obtain ⟨C,b,hC,hb,hk⟩ := Contact.eighth_range (Ω := Space Ω) q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨D,hD,hm⟩ := raw_modulus (Z:=Space Ω) q.beta
  filter_upwards [h' (1/b) (by positivity),point_cost e'.strength e'.rate hC hσ,
    (tendsto_roughThreshold_atTop_zero e'.f 4).eventually (ge_mem_nhds e'.top),
    eventually_ge_atTop (8:ℝ),eventually_ge_atTop (16*D),face_large q.beta] with M hp hn hz hM hd ht
  intro tₛ htₛ a t j i hma ha hf hs hc hi y hy x
  have hp' := hp htₛ hma ha hf hs hc hi y hy
  obtain ⟨U,hu,hv⟩ := prior_amplitude ha
    ((last_le a.r j (stepRadius t i^2)).trans hf.bound)
  obtain ⟨G,hG,_,ha'⟩ := ha.origin.represent j
  have hm' : 1 ≤ M := by linarith
  have hM' := zero_lt_one.trans_le hm'
  have hu' : 16*D/M^2 ≤ crossing M σ := by
    refine le_trans ?_ (crossing_lower hm' hσ)
    rw [div_le_div_iff₀ (by positivity) hM',one_mul,sq]
    exact mul_le_mul_of_nonneg_right hd hM'.le
  rw [← hma] at ht
  obtain ⟨G',hG',hh⟩ := record_channel ha hf ht
  have hw := step_small hh i
  have hj := hy.symbol.trans ha'
  have hfield z : ‖y.b.V z‖ ≤ U := by rw [hy.phase]; exact hv z
  exact peak_net hw.pos hw.unit hM hD hu' x (y.rawKernel (le_refl (1/4:ℝ)))
    (hm hw.pos hw.unit y hy.time)
    (point_charge hj hu hfield hw.pos hy.time hC hb (OffBall.Source.threshold e'.strength hm') hz
      (fun z => hk hw.pos hw.unit hw.pi hG y hj hy.time z (hy.ready z)) hp'
      (by unfold crossing; positivity) hn.1 hn.2)

theorem segment_quiet_cell (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (o : Optic (Space Ω) β)
    (hσ : 0 < σ) (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) :
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      a.i.length = M → AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → j ≤ a.r.k →
      priorSafe a P j → a.τ ≤ quarterTime t i → ∀ x : UnitTorus,
      ∃ E, Reads W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a x (M^8*stepRadius t i) E ∧ (supply P).real E ≤ 1/M^11 ∧
        ∀ z ∉ E, ∀ y, dist y x ≤ stepRadius t i →
          Quiet a W₀ (ticks a) j (stepRadius t i) o.κ (M^(-1/2+σ)) z y := by
  obtain ⟨D,hd,hs⟩ := segment_sites W₀ φ ψ m prof hl hb
  filter_upwards [hs,mask_budget_large (Ω:=Ω) q D,eventually_ge_atTop (1:ℝ),
    poly_inv (div_pos o.hk (by norm_num : (0:ℝ)<3)) 1 1] with M h₀ h₁ hM h₂
  rw [one_mul,pow_one] at h₂
  intro tₛ htₛ a t i j hma ha hj hp hi x
  have hv := (scales ha).1.trans hma
  obtain ⟨E,he,hp',h⟩ := mask_cell ha hj hp (zero_lt_one.trans_le hM) hd
    (h₀ htₛ hv ha.origin) t i x
  rw [hma] at hp'
  exact ⟨E,he.mono (mul_le_mul_of_nonneg_right h₁.1 (step_pos _ _).le),
    hp'.trans (h₁.2 hv),fun z hz y hy => quiet_flag hM hσ o.hk h₂ hi (h _ hz _ hy)⟩

def SegmentSmallFlags (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {σ : ℝ}, 0 < σ → σ ≤ 1/100 → ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ o : Optic (Space Ω) β, o.γ ≤ γ₁ →
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∀ i, a.τ ≤ quarterTime t i → Visits W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) a o M (stepRadius t i) (M^(-1/2+σ)) j

theorem segment_small_flags (h : SegmentPeelControl W₀ φ ψ q m L B J cap rates e)
    (prof : m.Profiles) (hl : 0 ≤ L+1) (hb : 0 < B) :
    SegmentSmallFlags W₀ φ ψ m L B J (cap) := by
  intro σ hσ hu
  obtain ⟨A,C,c,hA,hC,hc,hmodel⟩ := segment_represented W₀ φ ψ m prof L B
  refine ⟨c*σ/4,by positivity,?_⟩
  intro o ho
  filter_upwards [segment_quiet_cell (J:=J) W₀ φ ψ m o hσ prof hl hb,hmodel,
    narrow_threshold hC hc hσ hu o ho,segment_rare_peaks h hσ,poly_inv hc (4*C) 1,
    eventually_ge_atTop A,eventually_ge_atTop (10:ℝ)] with M hmask hm hn hp he ha hM
  have hh : 1 ≤ M := hA.trans ha
  have hM' := zero_lt_one.trans_le hh
  have hp' : 1/M^11+1/M^11 ≤ 1/M^10 := by
    rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show M^11 = M*M^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc' : C*Real.exp (-(c*M)) ≤ crossing M σ/4 := by
    rw [neg_mul,pow_one] at he
    linarith only [he,crossing_lower hh hσ]
  have hw' : 2*(M+M^2) ≤ M^8 := by
    calc
      _ ≤ M^3 := by nlinarith only [hM,mul_le_mul_of_nonneg_right hM (sq_nonneg M),sq_nonneg (M-1)]
      _ ≤ _ := pow_le_pow_right₀ hh (by decide)
  intro tₛ htₛ a j t hma h₀ hf hs hu₀ i hi
  have hw := step_pos t i
  have hv := (scales h₀).1.trans hma
  obtain ⟨l,hl',hlw,hpad,Y,hY,hf',he'⟩ := hm htₛ hv h₀ hf hi
  have ham : A ≤ M^8 := ha.trans (le_self_pow₀ hh (by decide))
  refine ⟨⟨l,hl',hpad.trans (mul_le_mul_of_nonneg_right ham hw.le)⟩,?_⟩
  intro x
  obtain ⟨U,hU,hpU,hsU⟩ := hmask htₛ hma h₀ hf.bound hs hi x
  by_cases hx : ∃ y, Frozen a (lastAt a.r j (stepRadius t i^2)) (stepRadius t i) y
  · obtain ⟨E,hreads,hgets,hgives⟩ := peak_cut hA (by positivity : 0 < M^2)
      hw (by unfold crossing; positivity : 0 < crossing M σ) ha hc' hY hf' hl' hlw hpad x W₀
      (a := a)
    have hE := hreads.mono (mul_le_mul_of_nonneg_right hw' hw.le)
    refine ⟨U ∪ E,(hU.both hE).1,?_,?_⟩
    · obtain ⟨y,hy⟩ := hx
      have hy' : (supply P).real E ≤ 1/M^11 := by
        refine (measureReal_mono ?_).trans (hp htₛ hma h₀ hf hs hu₀ hi y hy x)
        intro z hz
        simp only [Set.mem_setOf_eq,he' y hy z]
        exact hgives z hz
      exact (measureReal_union_le _ _).trans ((add_le_add hpU hy').trans hp')
    intro z hz u hu'
    refine ⟨hsU z (fun h => hz (.inl h)) u hu',?_⟩
    intro y hy p v
    rw [he' y hy z]
    exact le_of_not_gt fun hbad => hz (.inr (hgets z (hn hw (hY.size _) x u hu' p v hbad)))
  exact ⟨U,hU,hpU.trans ((le_add_of_nonneg_right (by positivity)).trans hp'),
    fun z hz u hu' => ⟨hsU z hz u hu',fun y hy => (hx ⟨y,hy⟩).elim⟩⟩

theorem segment_one_layer (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (o : Optic (Space Ω) β)
    (hσ : 0 < σ) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {φ : UnitTorusMollifier}, ∀ {a : Course (Space Ω) m} {t : ℝ} {i j : ℕ},
      Real.exp t ≤ 1 → Real.exp (-3*M) ≤ quarterTime t i → ⌈100*Real.log M⌉₊ < i →
      Visits W₀ φ a o M (stepRadius t i) (M^(-1/2+σ)) j →
      ∃ E, MeasurableSet E ∧ (supply P).real E ≤ Real.exp (-10*(Z*M)) ∧ ∀ z ∉ E,
      ∃ Q : UnitTorus → ℝ, Integrable Q ν ∧
        (∀ x, payment o a W₀ j t (M^(-1/2+σ)) ξ z i x ^4 ≤ Q x) ∧
        ∀ y, (∫ x, Q x * window (slope o t (i-⌈100*Real.log M⌉₊)) x y) ≤
          M^(-2+5*σ) * (stepRadius t (i-⌈100*Real.log M⌉₊))^4 := by
  obtain ⟨G₁,hG,hg⟩ := window_L1 o.hi
  filter_upwards [eventually_ge_atTop (512:ℝ),exp_dominate Z,
    budget hσ hG (priceFactor o q ξ) o.ξ] with M hm hx hk
  intro φ a t i j ht hl hi hv
  obtain ⟨h₀,hv⟩ := hv
  let s := stepRadius t i
  let r := stepRadius t (i-⌈100*Real.log M⌉₊)
  have hs : 0 < s := step_pos t i
  have hr : 0 < r := step_pos t _
  have hM : 0 < M := by linarith
  obtain ⟨_,hs',hu⟩ := age hl ht
  obtain ⟨hn,hs₀,hb,_,hc⟩ := cover_bounds hm hs hu hs'
  obtain ⟨hsr,hr'⟩ := ratio_large (by linarith : 1 ≤ M) hi t
  obtain ⟨f,hf,hf'⟩ := partition_cells hn
  have hu' (x : UnitTorus) := (hf' x).trans hs₀
  choose E h₁ h₂ h₃ using fun i => hv (unitScreeningGridCentre (cells s) i)
  obtain ⟨c,hc'⟩ := grid_flags hn E h₁ h₀ hb
  obtain ⟨R,hR,hp,h⟩ := weighted_everywhere hf hs hu' o.hi hsr E
    (fun i => reads_measurable (h₁ i)) h₂ (by positivity) c hc'
    (by positivity : 0 ≤ M^60) (ratio_fourth hm hs hr') (1/M^50) (hg hr)
  refine ⟨R,hR,hp.trans (hx hs hu hs'),fun z hz => ?_⟩
  exact ⟨_,upper_price hf (fun x he => h₃ (f x) z he x (hu' x)) (hg hr) (h z hz) (hk hc)⟩

def SegmentConcentrated (ζ₀ : Depth)
    (W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J K : ℝ) : Prop :=
  ∀ {σ : ℝ}, 0 < σ → σ ≤ 1/100 → ∃ γ₁ : ℝ, 0 < γ₁ ∧
  ∀ (o : Optic (Space Ω) β) {ξ : ℝ}, o.γ ≤ γ₁ → 0 ≤ ξ →
    ∃ D : ℝ, 1 ≤ D ∧
    ∀ᶠ M : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-9*(ζ₀.val*M)) ∧
        ∀ z ∉ E, ∀ n : ℕ, (∀ i ≤ n, a.τ ≤ stage t i) →
          Prices o t n ⌈D*Real.log M⌉₊ (payment o a W₀ j t (M^(-1/2+σ)) ξ z) (M^(-2+5*σ))

theorem SegmentSmallFlags.concentrated (h : SegmentSmallFlags W₀ φ ψ m L B J K) (Z : Depth) :
    SegmentConcentrated Z W₀ φ ψ m L B J K := by
  intro σ hσ hl
  obtain ⟨γ,hγ,hh⟩ := h hσ hl
  refine ⟨γ,hγ,?_⟩
  intro o ξ ho _
  refine ⟨100,by norm_num,?_⟩
  filter_upwards [hh o ho,segment_one_layer W₀ m o hσ Z.val ξ,
    eventually_ge_atTop (512:ℝ)] with M hv hb hm
  intro tₛ htₛ a j t hM ha hf hp hn
  have ht : Real.exp t ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (hf.inside.2.trans (Real.log_nonpos (Real.sqrt_nonneg _) ?_))
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using a.r.unit _ (min_le_right (j+1) a.r.k)⟩
  have hτ : Real.exp (-3*M) ≤ a.τ := hM ▸ record_micro ha
  let k := ⌈100*Real.log M⌉₊
  let I := {i : Fin (⌈3*M⌉₊+1) // k < i.val ∧ a.τ ≤ quarterTime t i.val}
  classical
  choose E he hE hQ using fun i : I => hb ht (hτ.trans i.2.2) i.2.1
    (hv htₛ hM ha hf hp hn i.1 i.2.2)
  refine ⟨⋃ i, E i,MeasurableSet.iUnion he,?_,?_⟩
  · have hc : (Fintype.card I:ℝ) ≤ (⌈3*M⌉₊:ℝ)+1 := by
      exact_mod_cast (Fintype.card_le_of_injective Subtype.val
        (Subtype.val_injective : Function.Injective (fun i : I => i.val))).trans_eq
          (Fintype.card_fin _)
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hE i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (layer_sum Z hm)
  intro z hz n hτ' i hi hi'
  have hu : a.τ ≤ quarterTime t i := hτ' (i+1) hi
  have hu' : i ≤ ⌈3*M⌉₊ := by
    exact_mod_cast (age (hτ.trans hu) ht).1.trans (Nat.le_ceil _)
  let u : I := ⟨⟨i,Nat.lt_succ_of_le hu'⟩,hi',hu⟩
  exact hQ u z (fun he => hz (mem_iUnion.mpr ⟨u,he⟩))

end Critical.Shield.Spatial.Quartic
end

noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance movedJointSoft_spatialQuarticFitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance movedJointSoft_spatialQuarticFitProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 275000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ} {ζ₀ : Depth}



open Quartic
variable {σ D : ℝ}

theorem segment_soft_joint (hr : SegmentScarceAt (bump ζ₀) W₀ φ ψ m L B J K)
    (hp : Quartic.SegmentConcentrated ζ₀ W₀ φ ψ m L B J K) :
    SegmentSoftJoint ζ₀ W₀ φ ψ m L B J K := by
  intro C ε η hC hε hη
  have hold := hr.joint_resolved hC hη
  obtain ⟨γ,hγ,hh⟩ := hr
  let σ := min (ε/16) (1/100)
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ' : σ ≤ 1/100 := min_le_right _ _
  have hs : 8*σ < ε := by linarith only [hε,show σ ≤ ε/16 from min_le_left _ _]
  obtain ⟨γ₁,hγ₁,he⟩ := hp hσ hσ'
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta (lt_min hγ hγ₁)
  obtain ⟨D,hD,hd⟩ := he o (ho.trans (min_le_right _ _)) (le_refl 0)
  have hθ : 0 < σ/(2*D) := div_pos hσ (by linarith)
  obtain ⟨p⟩ := Flexible.threshold o q 0 hθ
  obtain ⟨H,hrare⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ (ho.trans (min_le_left _ _)) p.positive p.unit p.large
  have hx := course_power W₀ o q (2*C) (H*priceFactor o q 0) q.setup.potential 0 hσ hσ' hs hD
  filter_upwards [hrare,hd,hold,hx,face_large q.beta,eventually_ge_atTop (2:ℝ)]
    with M hr₀ hd₀ ho₀ hx₀ ht hm
  intro tₛ htₛ a j t hM ha hf hp' hn
  subst M
  obtain ⟨G,hG,ch⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hpE,hg⟩ := critical_growth ch p hθ (hr₀ htₛ rfl ha hf hp' hn)
  obtain ⟨F,hF,hpF,hf'⟩ := hd₀ htₛ rfl ha hf hp' hn
  obtain ⟨T,hT,hpT,ht'⟩ := ho₀ htₛ rfl ha hf hp' hn
  refine ⟨E ∪ (F ∪ T),hE.union (hF.union hT),
    (measureReal_union_le _ _).trans ((add_le_add hpE
      ((measureReal_union_le _ _).trans (add_le_add hpF hpT))).trans (three_cost ζ₀ hm)),?_⟩
  intro z hz G' hG' R hR f hu hf₁ hsize
  have hE' : z ∉ E := fun he => hz (.inl he)
  have hF' : z ∉ F := fun he => hz (.inr (.inl he))
  have hT' : z ∉ T := fun he => hz (.inr (.inr he))
  refine ⟨?_,ht' z hT' hG' R hR f hu hf₁ hsize⟩
  obtain ⟨hu₁,hu₂⟩ := solved_cost hG' R hR f hu hf₁
  exact hx₀ ch rfl (record_micro ha) (face_ceiling ha hf) (bare_of_origin ha.origin z)
    ⟨R f,hR.inDomain f⟩ hu₁ hu₂ (hg z hE' _) (hf' z hF')


end Critical.Shield.Spatial.Deep
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance movedJointInputs_quarticJointChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}





open Alarm.OffBall.Source
theorem segment_joint_chain (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump ζ₀).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    SegmentJointChain ζ₀ W φ ψ m B := by
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hβ
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel⟩ := (segment_peel_control W φ ψ m 2 (by norm_num) family hB hT).exists
  intro J cap
  obtain ⟨e,he⟩ := hpeel J cap
  have hs := Spatial.Deep.segment_scarcity he (by norm_num) hB family hc hT hh hK hk' hm'
  intro C ε η hC hε hη
  exact Spatial.Deep.segment_soft_joint hs
    (Spatial.Quartic.SegmentSmallFlags.concentrated
      (Spatial.Quartic.segment_small_flags he family.profiles (by norm_num) hB) ζ₀) hC hε hη

theorem segment_joint_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump ζ₀).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    SegmentClipping W φ ψ (64*ζ₀.val) B ∧ SegmentJointChain ζ₀ W φ ψ m B := by
  refine ⟨?_,segment_joint_chain W φ ψ m hB family hc hT hh hδ hβ⟩
  obtain ⟨T,ht⟩ := hc
  refine ⟨max T 0,fun i hi hg _t htₛ => (ht i (le_trans (le_max_left _ _) hi) hg htₛ).trans
    (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (by dsimp only [Spatial.Deep.bump]; linarith)
    (le_trans (le_max_right _ _) hi)

end Room
end Gauge
end Critical.Shield.Method.Vary

end