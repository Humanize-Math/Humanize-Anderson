import Critical.TransitArcScalarThirdSpeed

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)



variable (a : RealAxis.HeatSymbol) (t : ℝ)

variable {μ V a t}


open Shield.Alarm.Mass (radiusTime pos)
open Warm (veil shade shade_pos shade_weight veil_pos)
variable {D : ℝ} {x : Column}
local notation "s" => radiusTime t


open Ordered (fourthLimit Fourth fourth_ring)
variable {Y : ℕ → ℝ → Channels Ω} {H g T r : ℝ} {n : ℕ}


open Origin
variable {N σ : ℝ}

theorem corner_price (hn : Wide N) (hx : 0 ≤ H) (r t : ℝ) :
    let K := Origin.root N
    384*Stay.traceMass*fourthLimit K (1/Real.sqrt N) H r t ≤
      K^7*H*(1/N+Real.exp (r-t)) := by
  intro K
  have hp := zero_lt_one.trans_le hn.1
  have hk : 32 ≤ K := by unfold K;linarith only [hn.2.1]
  have hk' : 1 ≤ K := by linarith only [hk]
  have hk₀ := zero_lt_one.trans_le hk'
  have he : 384*Stay.traceMass ≤ 2*K := by unfold K;linarith only [hn.2.2,hn.2.1]
  have hh : K^3 ≤ K^5 := pow_le_pow_right₀ hk' (by decide)
  rw [fourthLimit,Ordered.grow,div_pow,one_pow,Real.sq_sqrt hp.le]
  refine le_trans (b:=2*K*(4*(4*K^5*(H*(1/N))+4*K^5*H*Real.exp (r-t)))) ?_ ?_
  · refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    gcongr
  linarith only [mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ K^6*H*(1/N+Real.exp (r-t)))]

def cornerCost (N r t : ℝ) (n : ℕ) := 1/Origin.root N^n*(1/N+Real.exp (r-t))

theorem corner_prices (hn : Wide N) (hs : 0 ≤ σ) (r t : ℝ) :
    let K := Origin.root N
    let u := 1/Real.sqrt N
    let v := duoScale N σ
    384*Stay.traceMass*fourthLimit K u (u^4) r t ≤ cornerCost N r t 193 ∧
    384*Stay.traceMass*fourthLimit K u (v*u^3) r t ≤ σ*cornerCost N r t 133 := by
  intro K u v
  have hp := zero_lt_one.trans_le hn.1
  have hk : 0 < K := by unfold K;linarith only [hn.2.1]
  have hw : u = 1/K^50 := by
    unfold u K Origin.root
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  have hv : v = K^10*σ := rfl
  have hu : 0 < u := by unfold u;positivity
  have hv' : 0 ≤ v := by rw [hv];positivity
  constructor
  · refine (corner_price hn (by positivity : 0 ≤ u^4) r t).trans_eq ?_
    change K^7*u^4*(1/N+Real.exp (r-t)) = 1/K^193*(1/N+Real.exp (r-t))
    rw [hw]
    congr 1
    field_simp;ring
  refine (corner_price hn (by positivity : 0 ≤ v*u^3) r t).trans_eq ?_
  change K^7*(v*u^3)*(1/N+Real.exp (r-t)) = σ*(1/K^133*(1/N+Real.exp (r-t)))
  rw [hv,hw,← mul_assoc σ]
  congr 1
  field_simp;ring

end Critical.Tangent.Cubic.Feed.Scalar
