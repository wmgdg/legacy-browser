# Android.mk - Modern Browser for Android 2.3 (API 10, armeabi-v7a)
#
# Third-party sources are cloned by the GitHub Actions workflow into
#   jni/third_party/mbedtls   (Mbed TLS 3.6.x LTS)
#   jni/third_party/litehtml  (litehtml v0.8, includes the gumbo-parser)
LOCAL_PATH := $(call my-dir)
MBEDTLS    := $(LOCAL_PATH)/third_party/mbedtls
LITEHTML   := $(LOCAL_PATH)/third_party/litehtml

# ------------------------------------------------------------------ mbedtls
include $(CLEAR_VARS)
LOCAL_MODULE    := mbedtls_all
LOCAL_C_INCLUDES := $(MBEDTLS)/include $(MBEDTLS)/library
LOCAL_SRC_FILES := $(patsubst $(LOCAL_PATH)/%,%,$(wildcard $(MBEDTLS)/library/*.c))
LOCAL_CFLAGS    := -O2 -std=gnu99 -w
LOCAL_ARM_MODE  := arm
include $(BUILD_STATIC_LIBRARY)

# ------------------------------------------------------------------- gumbo
include $(CLEAR_VARS)
LOCAL_MODULE    := gumbo_parser
LOCAL_C_INCLUDES := $(LITEHTML)/src/gumbo/include $(LITEHTML)/src/gumbo/include/gumbo
LOCAL_SRC_FILES := $(patsubst $(LOCAL_PATH)/%,%,$(wildcard $(LITEHTML)/src/gumbo/*.c))
LOCAL_CFLAGS    := -O2 -std=gnu99 -w
include $(BUILD_STATIC_LIBRARY)

# ----------------------------------------------------------------- litehtml
include $(CLEAR_VARS)
LOCAL_MODULE    := litehtml_core
LOCAL_C_INCLUDES := $(LITEHTML)/include $(LITEHTML)/include/litehtml \
                    $(LITEHTML)/src/gumbo/include $(LITEHTML)/src/gumbo/include/gumbo
LOCAL_SRC_FILES := $(patsubst $(LOCAL_PATH)/%,%,$(wildcard $(LITEHTML)/src/*.cpp))
LOCAL_CPPFLAGS  := -O2 -std=c++11 -fexceptions -frtti -w
include $(BUILD_STATIC_LIBRARY)

# ------------------------------------------------------------ libmodernbrowser
include $(CLEAR_VARS)
LOCAL_MODULE    := modernbrowser
LOCAL_SRC_FILES := native_browser.cpp
LOCAL_C_INCLUDES := $(MBEDTLS)/include $(LITEHTML)/include $(LITEHTML)/include/litehtml
LOCAL_CPPFLAGS  := -O2 -std=c++11 -fexceptions -frtti
LOCAL_STATIC_LIBRARIES := litehtml_core gumbo_parser mbedtls_all
LOCAL_LDLIBS    := -llog -lz
include $(BUILD_SHARED_LIBRARY)
