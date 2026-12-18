# Application.mk - Modern Browser for Android 2.3 (API 10)
APP_PLATFORM := android-10
APP_ABI      := armeabi-v7a
APP_STL      := c++_static
APP_OPTIM    := release
APP_CFLAGS   := -O2 -fvisibility=hidden -ffunction-sections -fdata-sections
APP_CPPFLAGS := -std=c++11 -fexceptions -frtti -fvisibility=hidden
APP_LDFLAGS  := -Wl,--gc-sections
