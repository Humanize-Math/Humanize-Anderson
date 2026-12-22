import PaperAlignment.UniformDepth
import PaperAlignment.SecantDepth
import PaperAlignment.SecantRawSite
import PaperAlignment.TargetLine

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (secantPath p z c k i) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {K₀ C₀ : ℝ}

variable {ρ₀ : ℝ}

def NaturalBound (v : Gauge W φ m B L) (p z : State) (c : ℝ → ℝ)
    (k i n : ℕ) (r E θ M S : ℝ) : Prop :=
  ∃ e : State, HasDerivAt (secantPath p z c k i) e r ∧
  ∃ (d : Board v (secantInput L (secantPath p z c k i) r) L θ M) (p₀ : FlatBoard d.room.self_of_nhds θ S),
    d.good = d.room.self_of_nhds.safe (Board.level v L θ (Tangent.Radii.count L L θ)) ∧
    p₀.good = d.room.self_of_nhds.safe (v.grid.firstFace (-β*L)) ∧
    d.FilteredAtEnd ∧ p₀.MeasuredEnd ∧
    let a := Tangent.Radii.radius L L θ 0
    let Y := fixedColumn a ((secantPath p z c k i) r).2.1 e
    a^2 * |e.1| + (p₀.terminalRows.series Y).largest p₀.grid.part.count ≤
      E * secantNorm n p z k

theorem natural_norm {n : ℕ} (hn : 2 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (h : L ∈ Icc (n:ℝ) (n+1)) (p z : State) (k : ℕ) :
    arcSize N p z k/N ≤ 2*secantNorm n p z k := by
  have hp : (0:ℝ) < n := by linarith only [hn,hl,h.2]
  refine (secantNorm_compare (by linarith only [hn]) hl hu p z k).2.trans ?_
  unfold secantNorm
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_left (abs_nonneg _) hp h.1)) zero_le_two

theorem SecantWindow.natural_bound (s : v.SecantWindow N J R T A K₀ C₀ Q hb)
    (w : v.RawWindowAt J R Q θ M S K C hb)
    (hv : Board.ConstantTrialAt W φ m B J R θ M S L V) (hV : 8 ≤ V) (hN : 2 ≤ N)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (h : v.TargetTrack J R T ρ₀ p z c) (hi : i < k)
    (hρ : |ρ₀| < R) (hR : 4800*R ≤ Real.sqrt N)
    (hfree : ∀ {x : State} {u : ℝ}, Trajectory.Body.Safe β J L x →
      MeanPath.Interior (v.sample x) P R u → v.FreeLevel x)
    {d₀ : ℝ → ℝ} (hd₀ : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : ℝ,
      Inside L (Chord.atMass p z (t,y)) →
      MeanPath.Interior (v.sample (Chord.atMass p z (t,y))) P R ρ₀ → y = d₀ t) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∀ n : ℕ, L ∈ Icc (n:ℝ) (n+1) →
      v.NaturalBound p z c k i n r ((1+V)*(1601*(Q*2))) θ M S := by
  filter_upwards [h.secant_line s.strip hx hz hi] with r hf hr n hn
  have hp := zero_lt_one.trans_le s.scale
  let f := secantPath p z c k i
  have hr₀ := segment_mem hi (Ioo_subset_Icc_self hr)
  obtain ⟨_,hsafe,hin⟩ := h.2 _ hr₀
  have fr : v.FreeLevel (f r) := hfree hsafe hin
  obtain ⟨d,p₀,hd,hp₀,hfil,hend⟩ := w.grids fr.around
  have hQ := s.bound
  have hV' : 0 ≤ V := by linarith only [hV]
  have hQ' := zero_le_one.trans hQ
  by_cases hw : 0 < arcSize N p z k
  · have hs := div_pos hw hp
    have e := Chord.safe_ends hx hz v.pos
    have hg := secant_slope e s.strip.region.range s.strip.region.small s.opening.rates.small hi hr hp s.low hw
    have ha := secantDirection_bound hp p z k
    let e₀ := secantJet p z c k i r N
    have he : HasDerivAt f e₀ r := (hf hr).arc_direction (arcMatrix_derivative hp hw i r)
    have hgain := secant_velocity_price (f:=f) (r:=r) s.scale hs (le_refl 1) hg ha
    rw [one_mul] at hgain
    have hb' := FlatBoard.constant_target_depth h hρ hR hi hr he fr w.start d p₀ hd hp₀ hfil hend
      w.large hQ w.cost hp s.high hs (secantJet_kinetic p z c k i r hp hw) hg hgain
      w.scale w.small w.length w.jump w.trial hv
    refine ⟨e₀,he,d,p₀,hd,hp₀,hfil,hend,hb'.2.2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (natural_norm hN s.low s.high hn p z k) hQ') (by norm_num))
      (by positivity : 0 ≤ 1+V)).trans_eq (by ring)
  have hnon : ¬ 0 < Secant.weight N (clock z-clock p) (kinetic z-kinetic p) :=
    fun h => hw (arcSize_pos (Nat.zero_lt_of_lt hi) h)
  rw [Secant.weight,not_lt] at hnon
  have hy : clock z-clock p = 0 := abs_eq_zero.mp
    (le_antisymm (by linarith only [hnon,mul_nonneg hp.le (norm_nonneg (kinetic z-kinetic p))])
      (abs_nonneg _))
  have hg : kinetic z-kinetic p = 0 := norm_eq_zero.mp
    (le_antisymm (le_of_mul_le_mul_left
      (by rw [mul_zero]; linarith only [hnon,abs_nonneg (clock z-clock p)]) hp) (norm_nonneg _))
  have he (t y : ℝ) : Chord.atMass p z (t,y) = Chord.atMass p z (0,y) := by
    simp [Chord.atMass,Chord.clockAt,Chord.mat,hy,hg]
  have hs : secantPath p z c k i =ᶠ[𝓝 r] fun _ => Chord.atMass p z (0,d₀ 0) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    let x := GridLine.segmentAt k i t
    obtain ⟨_,hs,hm⟩ := h.2 x (GridLine.segment_mem hi (Ioo_subset_Icc_self ht))
    rw [he x] at hs hm
    have hh := hd₀ 0 (left_mem_Icc.mpr zero_le_one) (c x) hs.toInside hm
    change Chord.atMass p z (x,c x) = _
    rw [he x,hh]
  have hzero : HasDerivAt f 0 r :=
    (hasDerivAt_const r (Chord.atMass p z (0,d₀ 0))).congr_of_eventuallyEq hs
  refine ⟨0,hzero,d,p₀,hd,hp₀,hfil,hend,?_⟩
  have hsmall : ∀ t > (0:ℝ),
      (Tangent.Radii.radius L L θ 0)^2*|(0:State).1| +
        (p₀.terminalRows.series (fixedColumn (Tangent.Radii.radius L L θ 0) (f r).2.1 0)).largest
          p₀.grid.part.count ≤ (1+V)*(1601*(Q*t)) := by
    intro t ht
    exact (FlatBoard.constant_target_depth h hρ hR hi hr hzero fr w.start d p₀ hd hp₀ hfil hend
      w.large hQ w.cost hp s.high ht (by simpa using ht.le)
      (by simp; positivity) (by simp; positivity)
      w.scale w.small w.length w.jump w.trial hv).2.2
  have htend : Tendsto (fun t : ℝ => (1+V)*(1601*(Q*t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_const.mul (continuous_const.mul
      (continuous_const.mul continuous_id))) :
      Continuous (fun t : ℝ => (1+V)*(1601*(Q*t)))).continuousWithinAt
        (x:=0) (s:=Ioi (0:ℝ))).tendsto
  refine (ge_of_tendsto htend (eventually_mem_nhdsWithin.mono hsmall)).trans ?_
  simp [secantNorm,hy,hg]

end Gauge
end Critical.Shield.Method.Vary
